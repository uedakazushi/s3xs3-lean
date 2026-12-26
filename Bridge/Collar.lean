module
public import RegularAtlas

/-! The split collar, its full equivalence relation and its parametrization over the punctured disc. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

def liftNome (n : ℕ) : ℂ → ℂ := Function.Periodic.invQParam n

theorem nome_param (n : ℕ) (z : ℂ) : nome n z = Function.Periodic.qParam n z := by
  unfold nome rate Sheet.kappa Function.Periodic.qParam
  push_cast
  congr 1
  ring

theorem nome_lift {n : ℕ} (hn : 0 < n) {q : ℂ} (hq : q ≠ 0) :
    nome n (liftNome n q) = q := by
  rw [nome_param]
  exact Function.Periodic.qParam_right_inv (by positivity) hq

theorem lift_nome {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ∃ m : ℤ, liftNome n (nome n z) = z + m * n := by
  rw [nome_param]
  simpa only [liftNome,Complex.ofReal_natCast] using
    Function.Periodic.qParam_left_inv_mod_period (show (n : ℝ) ≠ 0 by positivity) z

theorem nome_small {n : ℕ} (hn : 0 < n) {p : ℂ → Prop} (h : ∀ᶠ t in high, p t) :
    ∀ᶠ q in 𝓝 (0 : ℂ), ∀ t, nome n t = q → p t := by
  obtain ⟨b,hb⟩ := high_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * b / n))]
    with q hq t ht
  apply hb
  rw [← Function.Periodic.norm_qParam_lt_iff (show 0 < (n : ℝ) by positivity),
    ← nome_param,ht]
  simpa only [Metric.mem_ball,dist_zero_right] using hq

theorem mem_shift {t : ℂ} (ht : t ∈ U) (n : ℕ) (m : ℤ) : t + m * (n : ℂ) ∈ U := by
  change 0 < _
  simpa using (show 0 < t.im from ht)

theorem gauge_sub (j : Fin 6) (t : ℂ) (a b : ℂ × ℂ) :
    gauge j t (-a+b) = -gauge j t a + gauge j t b := by
  refine Prod.ext rfl ?_
  simp [gauge]
  ring

namespace Six
variable (S : Six)

def collar (j : Fin 6) (t : ℂ) (w : ℂ × ℂ) :=
  S.raw ⟨mob (cuspFrame j) t,mob_maps _ _⟩ (ungauge j t w)

theorem collar_base (j t w) :
    (S.regularBase (S.collar j t w)).val = (S.M.base.act (cuspFrame j)).x (ofComplex t) := rfl

theorem collar_period (j : Fin 6) {t : ℂ} (ht : t ∈ U) (w : ℂ × ℂ) :
    S.collar j (t+width j) w = S.collar j t w := by
  let z : U := ⟨mob (cuspFrame j) t,mob_maps _ _⟩
  have ht' : t + (width j : ℂ) ∈ U := by change 0 < _; simpa using (show 0 < t.im from ht)
  have he : baseMap (generator j) z =
      ⟨mob (cuspFrame j) (t+width j),mob_maps _ _⟩ := Subtype.ext (frame_period j ht).1
  have h := S.raw_smul ⟨generator j,generator_mem j⟩ z (ungauge j t w)
  rw [S.fibreMap_generator,he] at h
  refine Eq.trans ?_ h
  unfold collar
  apply congrArg
  have h' := gauge_period j ht (ungauge j t w)
  rw [gauge_right _ ht] at h'
  exact (congrArg (ungauge j (t+width j)) h'.symm).trans (gauge_left _ ht' _)

theorem collar_int (j : Fin 6) {t : ℂ} (ht : t ∈ U) (w : ℂ × ℂ) (m : ℤ) :
    S.collar j (t + m * width j) w = S.collar j t w := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,
      S.collar_period j (mem_shift ht _ _),ih]
  | pred k ih =>
    have h := S.collar_period j (mem_shift ht (width j) (-(k:ℤ)-1)) w
    rw [show t + ((↑(-(k:ℤ)-1 : ℤ) : ℂ) * width j) + width j = t + (↑(-(k:ℤ)) : ℂ) *
      width j by push_cast; ring] at h
    exact h.symm.trans ih

theorem collar_lift (j : Fin 6) {t : ℂ} (ht : t ∈ U) (w : ℂ × ℂ) :
    S.collar j (liftNome (width j) (nome (width j) t)) w = S.collar j t w := by
  obtain ⟨m,hm⟩ := lift_nome (width_pos j) t
  rw [hm,S.collar_int j ht]

theorem collar_eq (j : Fin 6) :
    ∀ᶠ t in high, ∀ w v, S.collar j t w = S.collar j t v ↔
      -w + v ∈ lattice t S.τ (S.localPeriod j (nome (width j) t)) := by
  filter_upwards [high_mem,S.gauge_lattice j] with t ht h w v
  have he := (Function.LeftInverse.injective (gauge_left j ht))
  rw [collar,collar,S.raw_eq_same]
  have hh := he.mem_set_image (s := (lattice (mob (cuspFrame j) t) S.τ
    (S.σ (mob (cuspFrame j) t)) : Set (ℂ × ℂ))) (a := -ungauge j t w + ungauge j t v)
  rw [h,gauge_sub,gauge_right _ ht,gauge_right _ ht] at hh
  exact hh.symm


theorem raw_over {x : S.Regular} {z : U}
    (h : S.regularBase x = S.M.projection (halfPlane.symm z)) :
    ∃ w, S.raw z w = x := by
  obtain ⟨y,⟨he,hz⟩,_⟩ := S.mark h
  obtain ⟨t,w,rfl⟩ := S.point_surj y
  rw [pi_point] at hz
  obtain rfl := halfPlane.symm.injective hz
  exact ⟨w,he⟩

theorem collar_over {x : S.Regular} (j : Fin 6) {t : ℂ} (ht : t ∈ U)
    (h : (S.regularBase x).val = (S.M.base.act (cuspFrame j)).x (ofComplex t)) :
    ∃ w, S.collar j t w = x := by
  obtain ⟨w,hw⟩ := S.raw_over (z := ⟨mob (cuspFrame j) t,mob_maps _ _⟩) (Subtype.ext h)
  exact ⟨gauge j t w,by rw [collar,gauge_left _ ht,hw]⟩

def baseX (x : S.Regular) := (S.regularBase x).val
def baseT (x : S.Regular) := (S.baseX x)⁻¹

theorem baseX_continuous : Continuous S.baseX := continuous_subtype_val.comp S.base_continuous

/-- A disc on which the split lattice, the base and the volume formulas
hold for *every* logarithm of each nonzero parameter. -/
structure Disc (j : Fin 6) where
  φ : ℂ → ℂ
  u : ℂ → ℂ
  r : ℝ
  pos : 0 < r
  center : φ 0 = Sheet.omitted (S.M.index j)
  inj : InjOn φ (Metric.ball 0 r)
  hol : ∀ q ∈ Metric.ball (0 : ℂ) r, AnalyticAt ℂ φ q ∧ deriv φ q ≠ 0 ∧
    AnalyticAt ℂ u q ∧ u q ≠ 0 ∧ AnalyticAt ℂ (S.localPeriod j) q
  formula : ∀ t, nome (width j) t ∈ Metric.ball (0 : ℂ) r →
    t ∈ U ∧
    (∀ w, S.baseT (S.collar j t w) = φ (nome (width j) t) ∧
      S.baseX (S.collar j t w) ≠ 0) ∧
    (∀ w v, S.collar j t w = S.collar j t v ↔
      -w+v ∈ lattice t S.τ (S.localPeriod j (nome (width j) t))) ∧
    slash S.f (cuspFrame j) t = u (nome (width j) t) * deriv (nome (width j)) t

theorem exists_disc (j : Fin 6) : Nonempty (S.Disc j) := by
  obtain ⟨φ,hφ,hc,hd,hb⟩ := S.M.parameter j
  obtain ⟨u,hu,hu0,he⟩ := S.at_cusp j
  have H : ∀ᶠ t in high,
      ∀ w, S.baseT (S.collar j t w) = φ (nome (width j) t) ∧
        S.baseX (S.collar j t w) ≠ 0 := by
    filter_upwards [high_mem,high_lift.eventually hb] with t ht h w
    rw [← nome_eq,coe_of_mem ht] at h
    exact h
  have hi := hφ.hasStrictDerivAt.eventually_left_inverse hd
  have hg := hφ.eventually_analyticAt.and ((hφ.deriv.continuousAt.eventually_ne hd).and
    (hu.eventually_analyticAt.and ((hu.continuousAt.eventually_ne hu0).and
      (S.localPeriod_hol j).eventually_analyticAt)))
  have he' := nome_small (width_pos j) (high_mem.and (H.and ((S.collar_eq j).and he)))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (hi.and (hg.and he'))
  refine ⟨φ,u,r,hr,hc,?_,fun q hq => (hr' hq).2.1,
    fun t ht => (hr' ht).2.2 t rfl⟩
  intro q hq z hz h
  exact ((hr' hq).1.symm.trans (congrArg _ h)).trans (hr' hz).1

namespace Disc
variable {S} {j : Fin 6} (D : S.Disc j)

def point (_D : S.Disc j) (q : ℂ) (w : ℂ × ℂ) := S.collar j (liftNome (width j) q) w

theorem point_nome {t : ℂ} (ht : t ∈ U) (w : ℂ × ℂ) :
    D.point (nome (width j) t) w = S.collar j t w := S.collar_lift j ht w

theorem point_base {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) D.r) (hn : q ≠ 0) (w) :
    S.baseT (D.point q w) = D.φ q ∧ S.baseX (D.point q w) ≠ 0 := by
  have he := nome_lift (width_pos j) hn
  have h := (D.formula (liftNome (width j) q) (by rwa [he])).2.1 w
  rw [he] at h
  exact h

theorem point_surj {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) D.r) (hn : q ≠ 0)
    {x : S.Regular} (h : S.baseT x = D.φ q) : ∃ w, D.point q w = x := by
  have he := nome_lift (width_pos j) hn
  have ht := (D.formula _ (show nome (width j) (liftNome (width j) q) ∈ Metric.ball 0 D.r
    by rwa [he])).1
  exact S.collar_over j ht (inv_injective (h.trans (D.point_base hq hn 0).1.symm))

theorem point_eq {q p : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) D.r) (hn : q ≠ 0)
    (hp : p ∈ Metric.ball (0 : ℂ) D.r) (hp' : p ≠ 0) (w v) :
    D.point q w = D.point p v ↔ q = p ∧
      -w + v ∈ lattice (liftNome (width j) q) S.τ (S.localPeriod j q) := by
  have he := nome_lift (width_pos j) hn
  have hh := (D.formula _ (show nome (width j) (liftNome (width j) q) ∈ Metric.ball 0 D.r
    by rwa [he])).2.2.1 w v
  rw [he] at hh
  constructor
  · intro h
    have h' := (D.point_base hq hn w).1
    rw [h,(D.point_base hp hp' v).1] at h'
    have eq := D.inj hp hq h'
    subst p
    exact ⟨rfl,hh.mp h⟩
  · rintro ⟨rfl,h⟩
    exact hh.mpr h

end Disc

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.collar_int
#print axioms S3xS3.Analysis.Six.exists_disc
#print axioms S3xS3.Analysis.Six.Disc.point_surj
#print axioms S3xS3.Analysis.Six.Disc.point_eq
