module
public import PeriodKernel
public import S3xS3.Decagon.Exterior

/-! The endpoint criterion from contracting a loop in a displayed chart. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix

theorem E_one : E 1 = 1 := by simpa using E_int 1

theorem turn_ball {u : ℂ} {r : ℝ} (hu : E u ∈ Metric.ball 0 r) (s : ℝ) :
    E (u + (s:ℂ)) ∈ Metric.ball 0 r := by
  simpa only [Metric.mem_ball,dist_zero_right,Wide.exp_norm,Complex.add_im,
    Complex.ofReal_im,add_zero] using hu

theorem small_turn {r : ℝ} (hr : 0 < r) : ∃ u, E u ∈ Metric.ball (0 : ℂ) r := by
  obtain ⟨q,hq,hq'⟩ := small_unit hr
  exact ⟨L q, by rwa [E_L hq']⟩

theorem contracts_cont {A : Type*} [TopologicalSpace A] {f : A → ComplexModel}
    (hf : Continuous f) : Continuous (fun z : unitInterval × A => contract
      (unitInterval.symm z.1) (f z.2)) := by
  have h₁ : Continuous (fun z : unitInterval × A => ((unitInterval.symm z.1).val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (unitInterval.continuous_symm.comp continuous_fst))
  have hc (i) := (ev_cont i).comp (hf.comp (continuous_snd (X := unitInterval)))
  exact triple_cont (h₁.mul (hc 0)) (h₁.mul (hc 1)) (hc 2)

namespace Six
variable {S : Six} {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model}

/-- A loop specified in the vector coordinates can be tested for closure
by any displayed representative with constant last coordinate. -/
theorem Display.closes {P : Patch S.Regular} (C : S.Display P)
    (hp : IsCoveringMap p) (hd : ∀ t, MapsTo (contract t) P.domain P.domain)
    {g : ℝ → ComplexModel} (hg : Continuous g) (hm : ∀ a, g a ∈ P.domain)
    (he : g 0 = g 1) (hl : ∀ a, g a 2 = g 0 2)
    {f : ℝ → Y} (hf : Continuous f) (hf' : ∀ a, p (f a) = C.view (g a)) :
    f 1 = f 0 := by
  let H : C(unitInterval × ℝ,S.Model) := ⟨_,C.homeo.continuousOn.comp_continuous
    (contracts_cont hg) (fun z => hd _ (hm z.2))⟩
  have h₀ (a : ℝ) : H (0,a) = p (f a) := by
    rw [hf']
    change C.view (contract (unitInterval.symm 0) (g a)) = _
    simp [contract]
  let F : C(ℝ,Y) := ⟨f,hf⟩
  let K := hp.liftHomotopy H F h₀
  have hk (t a) : p (K (t,a)) = H (t,a) := congr_fun (hp.liftHomotopy_lifts H F h₀) (t,a)
  have hc : (fun a => K (1,a)) = fun _ => K (1,0) := by
    refine hp.eq_of_comp_eq (K.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const ?_ 0 rfl
    funext a
    simp only [Function.comp_apply,hk]
    change C.view (contract (unitInterval.symm 1) (g a)) =
      C.view (contract (unitInterval.symm 1) (g 0))
    simp only [unitInterval.symm_one,contract,hl a]
    simp
  have hn : (fun t => K (t,1)) = fun t => K (t,0) := by
    refine hp.eq_of_comp_eq (K.continuous.comp (continuous_id.prodMk continuous_const))
      (K.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 1 (congr_fun hc 1)
    funext t
    simp only [Function.comp_apply,hk]
    change C.view (contract (unitInterval.symm t) (g 1)) =
      C.view (contract (unitInterval.symm t) (g 0))
    rw [he]
  exact (hp.liftHomotopy_zero H F h₀ 1).symm.trans
    ((congr_fun hn 0).trans (hp.liftHomotopy_zero H F h₀ 0))


def cuspMark (j : Fin 6) (t : ℂ) : U := ⟨mob (cuspFrame j) t,mob_maps _ _⟩

variable (S) in
theorem in_cusp (j : Fin 6) {t} (ht : nome (width j) t ∈ Metric.ball 0 (S.disc j).r) :
    cuspMark j t ∈ S.active := (((S.disc j).formula t ht).2.1 0).2

namespace VectorLift
variable (L : S.VectorLift p)

def edge (j : Fin 6) (t : ℂ) (w : ℂ × ℂ) := L.get (cuspMark j t) (ungauge j t w)

theorem edge_proj (j : Fin 6) {t} (ht : nome (width j) t ∈ Metric.ball 0 (S.disc j).r)
    (w : ℂ × ℂ) : p (L.edge j t w) = S.embed ((S.disc j).point (nome (width j) t) w) := by
  rw [(S.disc j).point_nome ((S.disc j).formula _ ht).1]
  exact L.proj _ (S.in_cusp j ht) _

theorem edge_cont (j : Fin 6) {t : ℝ → ℂ} {w : ℝ → ℂ × ℂ}
    (ht : Continuous t) (hw : Continuous w)
    (hq : ∀ r, nome (width j) (t r) ∈ Metric.ball 0 (S.disc j).r) :
    Continuous (fun r => L.edge j (t r) (w r)) := by
  have hu (r : ℝ) := ((S.disc j).formula _ (hq r)).1
  have hm : Continuous (fun r => cuspMark j (t r)) :=
    ((mob_analytic _).continuousOn.comp_continuous ht hu).subtype_mk _
  have hb : Continuous (fun r => botRow (cuspFrame j) (t r)) :=
    (continuous_const.mul ht).add continuous_const
  have hg : Continuous (fun r => ungauge j (t r) (w r)) :=
    hw.fst.prodMk ((hw.snd.add ((continuous_const.mul ht).mul hw.fst)).div hb
      (fun r => botRow_ne _ (hu r)))
  exact L.cont.comp_continuous (hm.prodMk hg) fun r => ⟨S.in_cusp j (hq r),trivial⟩

theorem edge_step (j : Fin 6) {t} (hq : nome (width j) t ∈ Metric.ball 0 (S.disc j).r)
    (w : ℂ × ℂ) : L.edge j (t+width j) w = L.edge j t w := by
  have ht := ((S.disc j).formula t hq).1
  have ht' : t + (width j : ℂ) ∈ U := by change 0 < _; simpa using (show 0 < t.im from ht)
  have he : baseMap (generator j) (cuspMark j t) = cuspMark j (t+width j) :=
    Subtype.ext (frame_period j ht).1
  have ha := S.in_cusp j (t := t + width j) (by rwa [nome_period (width_pos j) ht])
  have h := L.get_change (S.in_cusp j hq) ha ⟨generator j,generator_mem j⟩ he (ungauge j t w)
  rw [S.fibreMap_generator] at h
  refine Eq.trans ?_ h
  unfold edge
  apply congrArg
  have h' := gauge_period j ht (ungauge j t w)
  rw [gauge_right _ ht] at h'
  exact (congrArg (ungauge j (t+width j)) h'.symm).trans (gauge_left _ ht' _)

theorem edge_kill (j : Fin 6) (v : Vec 4) :
    ∀ᶠ t in high, ∀ w,
      L.edge j t (w + periodHom t S.τ (S.localPeriod j (nome (width j) t)) (localBasis j *ᵥ v)) =
        L.edge j t w → v ∈ L.killed := by
  filter_upwards [S.gauge_vector j, (nome_zero (width_pos j))
    (Metric.ball_mem_nhds 0 (S.disc j).pos)] with t hg hq w he
  have ht := ((S.disc j).formula t hq).1
  apply L.kill (S.in_cusp j hq) (w := ungauge j t w)
  rw [← hg v] at he
  have hh (u : ℂ × ℂ) : ungauge j t (w + gauge j t u) = ungauge j t w + u := by
    rw [show ungauge j t (w + gauge j t u) = ungauge j t w +
      ungauge j t (gauge j t u) by
        apply Prod.ext <;> simp [ungauge]
        ring,gauge_left j ht]
  rw [edge,hh] at he
  exact he

end VectorLift

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.Display.closes
#print axioms S3xS3.Analysis.Six.VectorLift.edge_step
#print axioms S3xS3.Analysis.Six.VectorLift.edge_kill
