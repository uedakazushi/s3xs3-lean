module
public import NodalTransitions

/-! Uniform compact representatives for the five nodal ends. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

def coordBox (R T U' : ℝ) :=
  {x : ComplexModel | ‖x 0‖ ≤ R ∧ ‖x 1‖ ≤ T ∧ ‖x 2‖ ≤ U'}

theorem box_compact (R T U' : ℝ) : IsCompact (coordBox R T U') := by
  let f := fun p : ℂ × ℂ × ℂ => triple p.1 p.2.1 p.2.2
  have hf : Continuous f := triple_cont continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)
  have he : f '' (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 T ×ˢ Metric.closedBall 0 U') =
      coordBox R T U' := by
    ext x
    simp only [mem_image,mem_prod,Metric.mem_closedBall,dist_zero_right,coordBox,mem_ofPred_eq]
    exact ⟨fun ⟨p,h,he⟩ => he ▸ h,fun h => ⟨(x 0,x 1,x 2),h,triple_e x⟩⟩
  rw [← he]
  exact ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image hf

theorem frac_norm (x : ℝ) : ‖(↑(Int.fract x) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

theorem reduce_add {τ : ℂ} (hτ : τ.im ≠ 0) (z : ℂ) :
    ∃ m n : ℤ, ‖z + (m+n*τ)‖ ≤ 1 + ‖τ‖ := by
  let v := z.im / τ.im
  let u := z.re - v * τ.re
  refine ⟨-⌊u⌋,-⌊v⌋,?_⟩
  have he : z + (↑(-⌊u⌋ : ℤ) + ↑(-⌊v⌋ : ℤ) * τ) =
      (↑(Int.fract u) : ℂ) + ↑(Int.fract v) * τ := by
    apply Complex.ext
    · simp [-Int.self_sub_floor,Int.fract,u]; ring
    · simp [-Int.self_sub_floor,Int.fract,v]
      field_simp
      ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (frac_norm _) (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (frac_norm v) (norm_nonneg τ)))

theorem reduce_mul {q a : ℂ} (hq : q ≠ 0) (hr : ‖q‖ < 1) (ha : a ≠ 0) :
    ∃ l : ℤ, ‖q‖ < ‖a * q ^ l‖ ∧ ‖a * q ^ l‖ < 2 := by
  have hq' := norm_pos_iff.mpr hq
  have ha' := norm_pos_iff.mpr ha
  obtain ⟨l,hl,hl'⟩ := exists_zpow_btwn_of_lt_mul
    (show ‖q‖ / ‖a‖ < 2 / ‖a‖ * ‖q‖ by field_simp; linarith)
    (by positivity) hq' hr
  refine ⟨l,?_⟩
  rw [norm_mul,norm_zpow,mul_comm]
  exact ⟨(div_lt_iff₀ ha').mp hl,(lt_div_iff₀ ha').mp hl'⟩

namespace Six.Disc
variable {S : Six} {j : Fin 6} (D : S.Disc j)

def nodalBox := coordBox 2 1 (1+‖S.τ‖) ∩ node ⁻¹' Metric.closedBall 0 (D.r/2)

theorem nodalBox_compact : IsCompact D.nodalBox :=
  (box_compact _ _ _).inter_right (Metric.isClosed_closedBall.preimage node_cont)

theorem nodalBox_sub : D.nodalBox ⊆ D.nodal.domain :=
  fun _ hx => Metric.closedBall_subset_ball (half_lt_self D.pos) hx.2

theorem nodal_reps (hw : width j = 1) :
    ∀ᶠ q in 𝓝 (0 : ℂ), q ≠ 0 → ∀ w : ℂ × ℂ, ∃ x ∈ D.nodalBox,
      node x = q ∧ D.simple x = D.point q w := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (half_pos D.pos),
    Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq hr hn w
  have hd : q ∈ Metric.ball (0 : ℂ) D.r := Metric.closedBall_subset_ball (half_lt_self D.pos) hq
  have hr' : ‖q‖ < 1 := by simpa using hr
  obtain ⟨m,n,hm⟩ := reduce_add S.τ_im w.1
  let a := E (n*S.localPeriod j q) * E w.2
  have ha : a ≠ 0 := mul_ne_zero (E_ne _) (E_ne _)
  obtain ⟨l,hlo,hhi⟩ := reduce_mul hn hr' ha
  let b := a * q ^ l
  have hb : b ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hn)
  let x := triple b (q/b) (w.1+(m+n*S.τ))
  have he : node x = q := mul_div_cancel₀ q hb
  have hh : ‖q/b‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hb)).mpr hlo.le
  refine ⟨x,⟨⟨hhi.le,hh,hm⟩,show node x ∈ Metric.closedBall 0 (D.r/2) by rwa [he]⟩,he,?_⟩
  rw [simple,he,eq_comm,D.point_eq hd hn hd hn,period_mul_iff,hw]
  refine ⟨rfl,m,n,l,rfl,?_⟩
  change E (Analysis.L b) = _ * E (Analysis.L q)^l * _
  rw [E_L hb,E_L hn]
  unfold b a
  ring

end Six.Disc

end S3xS3.Analysis

#print axioms S3xS3.Analysis.reduce_add
#print axioms S3xS3.Analysis.reduce_mul
#print axioms S3xS3.Analysis.Six.Disc.nodalBox_compact
#print axioms S3xS3.Analysis.Six.Disc.nodal_reps
