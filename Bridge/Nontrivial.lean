module
public import CuspMaximum

/-! The concrete six parabolic periods cannot be a coboundary. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon.Period

theorem invariant_of_generators {u : ℂ → ℂ}
    (h : ∀ j, ∀ z ∈ U, u (mob (generator j) z) = u z) : Invariant u := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem _ hx => obtain ⟨j,rfl⟩ := hx; exact h j
  | one => intro z hz; rw [mob,one_smul,coe_of_mem hz]
  | mul x y _ _ hx hy =>
    intro z hz
    rw [mob_mul,hx _ (mob_maps _ _),hy z hz]
  | inv x _ hx =>
    intro z hz
    have he := hx _ (mob_maps x⁻¹ z)
    rw [← mob_mul,mul_inv_cancel,show mob 1 z = z by rw [mob,one_smul,coe_of_mem hz]] at he
    exact he.symm

namespace Six
variable (S : Six)

def proj (a b z : ℂ) := S.X z + a - z * (S.Y z + b)
def adjusted (a b : ℂ) (j : Fin 6) := S.k j + vq j * a - vp j * b
def scalar (a b z : ℂ) := S.proj a b z ^ 3 * S.f z

theorem proj_analytic (a b : ℂ) : AnalyticOnNhd ℂ (S.proj a b) U := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_upperHalfPlaneSet
  intro z hz
  exact (((S.P.first z hz).differentiableAt.add_const a).sub
    (differentiableAt_id.mul ((S.P.second z hz).differentiableAt.add_const b))).differentiableWithinAt

theorem proj_action (a b : ℂ) (j : Fin 6) {z : ℂ} (hz : z ∈ U) :
    S.proj a b (mob (generator j) z) * botRow (generator j) z =
      S.proj a b z + width j * (vp j - vq j * z) * S.adjusted a b j := by
  have h := S.action j hz
  simp only [values, step,Prod.mk.injEq] at h
  unfold proj adjusted
  rw [h.1,h.2.1,sub_mul,mul_right_comm (mob _ _),mob_times _ hz,
    (generator_rows j z).1,(generator_rows j z).2]
  ring

theorem scalar_analytic (a b : ℂ) : AnalyticOnNhd ℂ (S.scalar a b) U :=
  fun z hz => ((S.proj_analytic a b z hz).pow 3).mul (S.R.hol z hz)

theorem scalar_invariant {a b : ℂ} (hc : ∀ j, S.adjusted a b j = 0) :
    Invariant (S.scalar a b) := by
  apply invariant_of_generators
  intro j z hz
  have h := S.proj_action a b j hz
  rw [hc j,mul_zero,add_zero] at h
  rw [scalar,scalar,S.R.generator_weight j z hz,mul_comm (S.f z),
    ← mul_assoc,← mul_pow,h]

/-- In the frame the coefficient of the linear term is exactly the
translated period, in units of the cusp width. -/
theorem proj_frame (a b : ℂ) (j : Fin 6) :
    ∀ᶠ z in high, S.proj a b (mob (cuspFrame j) z) * botRow (cuspFrame j) z =
      S.adjusted a b j * z +
        (((S.K j).x + a) * (cuspFrame j).val 1 1 -
         ((S.K j).y + b) * (cuspFrame j).val 0 1) + (S.L j).C (nome (width j) z) := by
  filter_upwards [(S.K j).projection a b] with z hz
  rw [proj,hz]
  unfold botRow topRow adjusted k vp vq
  ring

theorem scalar_vanishes {a b : ℂ} (j : Fin 6) (hc : S.adjusted a b j = 0) :
    Vanishes (S.scalar a b) (cuspFrame j) := by
  obtain ⟨v,hv,_,he⟩ := S.R.expansion (width_pos j) (S.M.parameter j)
  have hq := nome_zero (width_pos j)
  have hC := (S.L j).holC.continuousAt.tendsto.comp hq
  have hv' := hq.mul (hv.continuousAt.tendsto.comp hq)
  rw [zero_mul] at hv'
  let t := ((S.K j).x + a) * (cuspFrame j).val 1 1 - ((S.K j).y + b) * (cuspFrame j).val 0 1
  have ht := ((hC.const_add t).pow 3).mul hv'
  rw [mul_zero] at ht
  have h : Tendsto (S.scalar a b ∘ mob (cuspFrame j)) high (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [S.proj_frame a b j,he,high_mem] with z hz he' hzu
    rw [hc,zero_mul,zero_add] at hz
    simp only [Function.comp_apply,t]
    rw [← hz,← he',slash,scalar]
    have hd := botRow_ne (cuspFrame j) hzu
    field_simp
  simpa only [Vanishes,Function.comp_def,mob_coe] using h.comp high_coe

theorem nontrivial : ¬ Coboundary (S.k 0) (S.k 1) (S.k 2) (S.k 3) (S.k 4) (S.k 5) := by
  rintro ⟨a,b,h⟩
  have hc (j) : S.adjusted a b j = 0 := by rw [adjusted,S.coboundary h]; ring
  have hzero := (S.scalar_invariant hc).zero (S.scalar_analytic a b).differentiableOn
    (fun j => S.scalar_vanishes j (hc j))
  obtain ⟨z,hz,hn⟩ := S.P.nonzero_projection S.R.ne a b
  exact hn (hzero z hz)

theorem periods :
    ∃! p : ℂ × ℂ,
      S.k 1 - 2*S.k 0 - 3*S.k 5 = p.1 ∧
      S.k 2 - 2*S.k 0 - 5*S.k 5 = 2*p.1 + 3*p.2 ∧
      S.k 3 - 2*S.k 0 - 7*S.k 5 = p.1 + 7*p.2 ∧
      S.k 4 - S.k 0 - 5*S.k 5 = 4*p.2 ∧
      p.2 ≠ 0 ∧ (-p.1/p.2)^2 + (-p.1/p.2) + 5 = 0 ∧ (-p.1/p.2).im ≠ 0 :=
  period_of_fixed (S.fixed (coe_mem UpperHalfPlane.I)) S.nontrivial

end Six


/-- The topologically marked torus family is now realized with all six
parabolics, with no coordinate, sign, limit or period assumptions. -/
theorem exists_marked_family :
    ∃ (S : Six) (A B : ℂ) (F : Decagon.Period.Family U),
      S.k 1-2*S.k 0-3*S.k 5 = A ∧ S.k 2-2*S.k 0-5*S.k 5 = 2*A+3*B ∧
      S.k 3-2*S.k 0-7*S.k 5 = A+7*B ∧ S.k 4-S.k 0-5*S.k 5 = 4*B ∧
      B ≠ 0 ∧ (-A/B)^2 + (-A/B) + 5 = 0 ∧ (-A/B).im ≠ 0 ∧
      (∀ z, F.t z = z.val ∧ F.τ z = -A/B ∧
        F.σ z = -S.proj (-S.k 0-2*S.k 5) (S.k 5) z.val / B) ∧
      IsProperMap (Prod.fst ∘ F.trivialization) := by
  obtain ⟨S⟩ := Six.exists_six
  exact ⟨S,family_from_six S.P S.c0 S.c1 S.c2 S.c3 S.c4 S.c5 S.nontrivial⟩

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.proj_action
#print axioms S3xS3.Analysis.Six.nontrivial
#print axioms S3xS3.Analysis.Six.periods
#print axioms S3xS3.Analysis.exists_marked_family
