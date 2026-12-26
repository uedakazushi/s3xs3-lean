module
public import Ends

/-! The logarithmic translation along the second period at the ordinary value x = 0. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

theorem log_branch {q : ℂ} (hq : q ≠ 0) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g q ∧
    ∀ᶠ w in 𝓝 q, ∃ n : ℤ, L w = g w + n := by
  have hd : deriv E (L q) ≠ 0 := by
    rw [E_deriv]
    exact mul_ne_zero Sheet.kappa_ne (E_ne _)
  obtain ⟨g,hg,_,_,he⟩ := Sheet.local_inverse (E_hol (L q)) hd
  rw [E_L hq] at hg he
  refine ⟨g,hg,?_⟩
  filter_upwards [he,continuousAt_id.eventually_ne hq] with w hw hw'
  exact E_eq.mp ((E_L hw').trans hw.symm)

namespace Six
variable (S : Six)

structure Ordinary where
  ψ : ℂ → ℂ
  r : ℝ
  pos : 0 < r
  inv : ∀ q ∈ Metric.ball (0 : ℂ) r, AnalyticAt ℂ ψ q ∧ deriv ψ q ≠ 0 ∧
    ψ q ∈ U ∧ S.M.base.coord (ψ q) = q

theorem exists_ordinary : Nonempty S.Ordinary := by
  obtain ⟨z,hz⟩ := S.M.base.hits (w := 0) (by
    change Belyi.D.eval 0 ≠ 0
    norm_num [Belyi.D])
  obtain ⟨ψ,hψ,h₀,hd,he⟩ := Sheet.local_inverse (S.M.base.analytic_coord _ (coe_mem z))
    (S.M.base.deriv_ne (coe_mem z))
  rw [Sheet.coord_coe,hz] at hψ h₀ hd he
  have hu := hψ.continuousAt.eventually
    (isOpen_upperHalfPlaneSet.eventually_mem (show ψ 0 ∈ U by rw [h₀]; exact coe_mem _))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hψ.eventually_analyticAt.and
    ((hψ.deriv.continuousAt.eventually_ne hd).and (hu.and he)))
  exact ⟨ψ,r,hr,fun _ hq => h hq⟩

theorem uniform_base {x} (hx : x ∈ tube U) :
    S.baseX (S.uniform x) = S.M.base.coord (x 0) := by
  rw [S.uniform_apply hx]
  change S.M.base.x (halfPlane.symm ⟨x 0,hx⟩) = S.M.base.x (ofComplex (x 0))
  exact congrArg _ (UpperHalfPlane.coe_injective (coe_of_mem hx).symm)

namespace Ordinary
variable {S} (D : S.Ordinary)

def dom := Metric.ball (0 : ℂ) D.r
def v (q : ℂ) := S.σ (D.ψ q)
def fibre (q : ℂ) (p : ℂ × ℂ) := S.uniform (triple (D.ψ q) p.1 p.2)
def shift (q t : ℂ) (p : ℂ × ℂ) := (p.1+t*S.τ,p.2+t*D.v q)
def plain (x : ComplexModel) := D.fibre (x 0) (x 1,x 2)
def translated (x : ComplexModel) :=
  D.fibre (x 0) (D.shift (x 0) (Analysis.L (x 0)) (x 1,x 2))
def coeff (x : ComplexModel) := S.f (D.ψ (x 0)) * deriv D.ψ (x 0)

theorem v_hol {q} (hq : q ∈ D.dom) : AnalyticAt ℂ D.v q :=
  (S.σ_analytic _ (D.inv _ hq).2.2.1).comp (D.inv _ hq).1

theorem fibre_base {q} (hq : q ∈ D.dom) (p) : S.baseX (D.fibre q p) = q :=
  (S.uniform_base (x := triple (D.ψ q) p.1 p.2) (D.inv _ hq).2.2.1).trans (D.inv _ hq).2.2.2

theorem fibre_eq {q} (hq : q ∈ D.dom) (p w : ℂ × ℂ) :
    D.fibre q p = D.fibre q w ↔ -p+w ∈ lattice (D.ψ q) S.τ (D.v q) := by
  have h (p : ℂ × ℂ) : triple (D.ψ q) p.1 p.2 ∈ tube U := (D.inv _ hq).2.2.1
  rw [fibre,fibre,S.uniform_apply (h p),S.uniform_apply (h w)]
  exact S.raw_eq_same ⟨D.ψ q,(D.inv _ hq).2.2.1⟩ p w

theorem fibre_surj {q} (hq : q ∈ D.dom) {x : S.Regular} (hx : S.baseX x = q) :
    ∃ p, D.fibre q p = x := by
  let z : U := ⟨D.ψ q,(D.inv _ hq).2.2.1⟩
  have hb := D.fibre_base hq (0,0)
  rw [fibre,S.uniform_apply (x := triple (D.ψ q) 0 0) z.property] at hb
  obtain ⟨p,hp⟩ := S.raw_over (z := z) (Subtype.ext (hx.trans hb.symm))
  exact ⟨p,by rw [fibre,S.uniform_apply (x := triple (D.ψ q) p.1 p.2) z.property]; exact hp⟩

theorem shift_period {q} (hq : q ∈ D.dom) (p : ℂ × ℂ) (t : ℂ) (n : ℤ) :
    D.fibre q (D.shift q (t+n) p) = D.fibre q (D.shift q t p) := by
  symm
  rw [D.fibre_eq hq,mem_lattice]
  exact ⟨0,0,0,n,Prod.ext (by simp [period,shift]; ring) (by simp [period,shift]; ring)⟩

theorem shift_eq {q} (hq : q ∈ D.dom) (p w : ℂ × ℂ) (t : ℂ) :
    D.fibre q (D.shift q t p) = D.fibre q (D.shift q t w) ↔ D.fibre q p = D.fibre q w := by
  have he : -D.shift q t p + D.shift q t w = -p+w := by
    ext <;> simp [shift] <;> ring
  rw [D.fibre_eq hq,D.fibre_eq hq,he]

theorem translated_eq {x y : ComplexModel} (hx : x 0 ∈ D.dom) (hy : y 0 ∈ D.dom) :
    D.translated x = D.translated y ↔ D.plain x = D.plain y := by
  by_cases he : x 0 = y 0
  · rw [translated,translated,plain,plain,he]
    exact D.shift_eq hy _ _ _
  · have h (p w) (h' : D.fibre (x 0) p = D.fibre (y 0) w) : False :=
      he ((D.fibre_base hx _).symm.trans ((congrArg S.baseX h').trans (D.fibre_base hy _)))
    exact iff_of_false (h _ _) (h _ _)

theorem unit {x} (hx : x ∈ tube D.dom) : D.coeff x ≠ 0 :=
  mul_ne_zero (S.R.ne _ (D.inv _ hx).2.2.1) (D.inv _ hx).2.1

theorem coeff_hol {x} (hx : x ∈ tube D.dom) : ContDiffAt ℂ ω D.coeff x :=
  ((((S.R.hol _ (D.inv _ hx).2.2.1).comp (D.inv _ hx).1).contDiffAt.comp x
    (ev_hol 0 _))).mul ((D.inv _ hx).1.deriv.contDiffAt.comp x (ev_hol 0 _))

theorem plain_fits {x} (hx : x ∈ tube D.dom) : S.Fits D.plain D.coeff x := by
  have hg := (D.inv _ hx).1
  refine ⟨reparam D.ψ x,(D.inv _ hx).2.2.1,reparam D.ψ,rfl,reparam_hol hg,EventuallyEq.rfl,?_⟩
  rw [reparam_jac hg]
  rfl


theorem translated_fits {x} (hx : x ∈ tube D.dom) (hn : x 0 ≠ 0) :
    S.Fits D.translated D.coeff x := by
  obtain ⟨g,hg,he⟩ := log_branch hn
  let u := fun q => g q * S.τ
  let v := fun q => g q * D.v q
  let G := tri D.ψ u (fun _ => 1) (fun _ => 0) v
  have hu : AnalyticAt ℂ u (x 0) := hg.mul analyticAt_const
  have hv : AnalyticAt ℂ v (x 0) := hg.mul (D.v_hol hx)
  have hψ := (D.inv _ hx).1
  refine ⟨G x,(D.inv _ hx).2.2.1,G,rfl,
    tri_hol hψ hu analyticAt_const analyticAt_const hv,?_,?_⟩
  · filter_upwards [(tube_open (show IsOpen D.dom from Metric.isOpen_ball)).eventually_mem hx,
      (ev_cont 0).continuousAt.eventually he] with y hy hy'
    obtain ⟨n,hny⟩ := hy'
    rw [translated,hny,D.shift_period hy]
    simp [G,tri,u,v,fibre,shift]
  · rw [show jac G x = deriv D.ψ (x 0) * 1 from
      tri_jac hψ hu analyticAt_const analyticAt_const hv,mul_one]
    rfl

def patch : Patch S.Regular where
  domain := tube D.dom
  live := {x | x 0 ≠ 0}
  param := D.translated
  coeff := D.coeff
  isOpen := tube_open Metric.isOpen_ball
  live_open := isOpen_ne_fun (ev_cont 0) continuous_const
  dense x _ := (ev_frequently x).mono fun _ h => h.1
  hol _ h := D.coeff_hol h
  unit _ h := D.unit h

def chart : S.Located none where
  P := D.patch
  base x := x 0
  continuousAt _ _ := (ev_cont 0).continuousAt
  fits _ := D.translated_fits
  nonzero _ h hl := (D.fibre_base h _).symm ▸ (show _ ≠ _ from hl)
  onLive _ h _ := D.fibre_base h _
  boundary _ _ h := not_not.mp h


theorem separated : D.patch.Separated := by
  intro x hx
  obtain ⟨e,he,hf⟩ := ((D.plain_fits hx).local_map (D.unit hx)) x rfl
  filter_upwards [(D.patch.isOpen.prod D.patch.isOpen).eventually_mem
    (show (x,x) ∈ _ ×ˢ _ from ⟨hx,hx⟩),(e.open_source.prod e.open_source).eventually_mem
    (show (x,x) ∈ _ ×ˢ _ from ⟨he,he⟩)] with p hp hp' ho
  apply e.injOn hp'.1 hp'.2
  rw [← hf]
  exact (D.translated_eq hp.1 hp.2).mp ho.2.2

theorem meets_plain {x y} (hx : x ∈ D.patch.domain) (hy : y ∈ D.patch.domain)
    (h : D.patch.Meets D.patch x y) : D.plain x = D.plain y := by
  have hf := ((D.plain_fits hx).local_map (D.unit hx)).continuousAt rfl
  have hg := ((D.plain_fits hy).local_map (D.unit hy)).continuousAt rfl
  refine tendsto_nhds_unique_of_frequently_eq (hf.tendsto.comp (continuous_fst.tendsto (x,y)))
    (hg.tendsto.comp (continuous_snd.tendsto (x,y))) (h.mp ?_)
  filter_upwards [(D.patch.isOpen.prod D.patch.isOpen).eventually_mem
    (show (x,y) ∈ _ ×ˢ _ from ⟨hx,hy⟩)] with p hp ho
  exact (D.translated_eq hp.1 hp.2).mp ho.2.2

theorem compatible : D.patch.Compatible D.patch := by
  intro x hx y hy h
  have he := D.meets_plain hx hy h
  obtain ⟨g,rfl,hg,he',ha⟩ := (D.plain_fits hx).change (D.plain_fits hy) (D.unit hy) he
  refine ⟨g,rfl,hg,?_,ha⟩
  filter_upwards [D.patch.isOpen.eventually_mem hx,
    hg.continuousAt.eventually (D.patch.isOpen.eventually_mem hy),he'] with u hu hv he' hn
  have h' := (D.translated_eq hu hv).mpr he'
  have hh : u 0 = g u 0 := (D.fibre_base hu _).symm.trans
    ((congrArg S.baseX h').trans (D.fibre_base hv _))
  exact ⟨hn,show g u 0 ≠ 0 by rw [← hh]; exact hn,h'⟩


theorem reps {q} (hq : q ∈ D.dom) (p : ℂ × ℂ) :
    ∃ z w : ℂ, ‖z‖ ≤ 1+‖S.τ‖ ∧ ‖w‖ ≤ 1+‖D.ψ q‖ ∧
      D.translated (triple q z w) = D.fibre q p := by
  let u := Analysis.L q
  obtain ⟨m,n,h₁⟩ := reduce_add S.τ_im (p.1-u*S.τ)
  have hm : (D.ψ q).im ≠ 0 := (show 0 < (D.ψ q).im from (D.inv _ hq).2.2.1).ne'
  obtain ⟨k,l,h₂⟩ := reduce_add hm (p.2-u*D.v q+n*D.v q)
  refine ⟨_,_,h₁,h₂,?_⟩
  symm
  simp only [translated,triple₀,triple₁,triple₂,D.fibre_eq hq,mem_lattice]
  exact ⟨k,-l,m,n,Prod.ext (by simp [period,shift,u]; ring)
    (by simp [period,shift,u]; ring)⟩

def box := coordBox (D.r/2) (1+‖S.τ‖) (2+‖D.ψ 0‖)

theorem box_sub : D.box ⊆ D.patch.domain := by
  intro x hx
  exact Metric.closedBall_subset_ball (half_lt_self D.pos)
    (show x 0 ∈ Metric.closedBall (0 : ℂ) (D.r/2) by simpa using hx.1)

def fill : S.Filling none where
  I := Unit
  finite := inferInstance
  chart _ := D.chart
  compatible _ _ := D.compatible
  separated _ := D.separated
  compact := by
    refine ⟨fun _ => D.box,fun _ => ⟨box_compact _ _ _,D.box_sub⟩,?_⟩
    have hh := (D.inv 0 (Metric.mem_ball_self D.pos)).1.continuousAt.norm.eventually_lt
      continuousAt_const (show ‖D.ψ 0‖ < 1+‖D.ψ 0‖ by linarith)
    change ∀ᶠ q in 𝓝 (0 : ℂ), _
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (half_pos D.pos),hh] with q hq h x hx he
    have hq' : q ∈ D.dom := Metric.closedBall_subset_ball (half_lt_self D.pos) hq
    obtain ⟨p,rfl⟩ := D.fibre_surj hq' he
    obtain ⟨z,w,hz,hw,ht⟩ := D.reps hq' p
    have hn : q ≠ 0 := (D.fibre_base hq' p) ▸ hx
    exact ⟨(),triple q z w,⟨by simpa using hq,hz,show ‖w‖ ≤ 2+‖D.ψ 0‖ by linarith⟩,hn,ht⟩

end Ordinary

/-- Keep the indexing transparent for the meridian computations. -/
def cuspFill (j : Fin 6) : S.Filling (some j) :=
  Fin.lastCases ((S.exists_disc 5).some.wideFill (Wide.angle_exists S).some)
    (fun i => (S.exists_disc i.castSucc).some.simpleFill (by simp [width])) j

def fills : (e : EndIndex) → S.Filling e
  | none => S.exists_ordinary.some.fill
  | some j => S.cuspFill j

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.Ordinary.shift_period
#print axioms S3xS3.Analysis.Six.Ordinary.translated_fits
#print axioms S3xS3.Analysis.Six.Ordinary.compatible
#print axioms S3xS3.Analysis.Six.Ordinary.fill
#print axioms S3xS3.Analysis.Six.fills
