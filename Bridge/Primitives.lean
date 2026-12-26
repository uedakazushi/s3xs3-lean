module
public import ForMathlib.Analysis.Complex.UpperHalfPlane.Cayley
public import ForMathlib.Analysis.Complex.AnalyticSquareRoot
public import Mathlib.Analysis.Complex.HasPrimitives

/-! Primitives and the square root on the upper half-plane. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open UpperHalfPlane Metric Complex Filter
open scoped ComplexConjugate Topology

local notation "U" => upperHalfPlaneSet

/-- The Cayley maps as total functions on ℂ, used only on their open domains. -/
def toDisk (a : UpperHalfPlane) (z : ℂ) := (z - a) / (z - conj (a : ℂ))
def fromDisk (a : UpperHalfPlane) (w : ℂ) := (a - w * conj (a : ℂ)) / (1 - w)

theorem toDisk_mem (a : UpperHalfPlane) {z : ℂ} (hz : z ∈ U) :
    toDisk a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right]
  exact norm_cayley_lt_one a ⟨z,hz⟩

theorem fromDisk_mem (a : UpperHalfPlane) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    fromDisk a w ∈ U := by
  rw [mem_ball, dist_zero_right] at hw
  exact cayleyInv_im_pos a ⟨w,hw⟩

theorem leftInv (a : UpperHalfPlane) {z : ℂ} (hz : z ∈ U) :
    fromDisk a (toDisk a z) = z :=
  congrArg (fun x : UpperHalfPlane => (x : ℂ)) (cayleyFromDisc_cayleyToDisc a ⟨z,hz⟩)

theorem toDisk_diff (a : UpperHalfPlane) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (toDisk a) z := by
  have hd : z - conj (a : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.conj_im] at hi
    exact (not_lt_of_ge (hi.trans_le (neg_nonpos.mpr a.im_pos.le))) hz
  exact (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) hd

theorem fromDisk_diff (a : UpperHalfPlane) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fromDisk a) w := by
  have hd : 1 - w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, mem_ball, dist_zero_right, norm_one] at hw
    exact lt_irrefl _ hw
  unfold fromDisk
  fun_prop (disch := assumption)

/-- Pull the differential back to the unit disk, integrate there, and compose
with the Cayley map. Inverting the derivative needs no choice of a branch. -/
theorem exact_upper {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) : IsExactOn g U := by
  let a : UpperHalfPlane := UpperHalfPlane.I
  have hd : DifferentiableOn ℂ (fromDisk a) (ball 0 1) :=
    fun _ hw => (fromDisk_diff a hw).differentiableWithinAt
  have h := (hg.comp hd (fun _ hw => fromDisk_mem a hw)).mul
    (hd.analyticOnNhd isOpen_ball).deriv.differentiableOn
  obtain ⟨G,hG⟩ := h.isExactOn_ball
  refine ⟨G ∘ toDisk a, fun z hz => ?_⟩
  have h₁ := (toDisk_diff a hz).hasDerivAt
  have h₂ := (fromDisk_diff a (toDisk_mem a hz)).hasDerivAt
  have hi : deriv (fromDisk a) (toDisk a z) * deriv (toDisk a) z = 1 := by
    apply (h₂.comp z h₁).unique
    apply (hasDerivAt_id z).congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact leftInv a hw
  simpa only [Pi.mul_apply, Function.comp_apply, leftInv a hz, mul_assoc, hi, mul_one]
    using (hG _ (toDisk_mem a hz)).comp z h₁

/-- Differential equations for the two successive primitives. -/
structure PrimitiveData (f F₁ F₂ h : ℂ → ℂ) : Prop where
  first : ∀ z ∈ U, HasDerivAt F₁ (z * f z) z
  second : ∀ z ∈ U, HasDerivAt F₂ (f z) z
  central : ∀ z ∈ U, HasDerivAt h ((F₁ z - z * F₂ z) * f z) z

theorem primitives {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F₁ F₂ h, PrimitiveData f F₁ F₂ h := by
  obtain ⟨F₁,h₁⟩ := exact_upper (differentiableOn_id.mul hf)
  obtain ⟨F₂,h₂⟩ := exact_upper hf
  have h₁' : DifferentiableOn ℂ F₁ U :=
    fun _ hz => (h₁ _ hz).differentiableAt.differentiableWithinAt
  have h₂' : DifferentiableOn ℂ F₂ U :=
    fun _ hz => (h₂ _ hz).differentiableAt.differentiableWithinAt
  obtain ⟨h,hh⟩ := exact_upper ((h₁'.sub (differentiableOn_id.mul h₂')).mul hf)
  exact ⟨F₁,F₂,h,h₁,h₂,hh⟩

open Complex.AnalyticSquareRoot in
/-- Input: the meromorphic quotient with zero local order, including its
removable singularities. Output: a nonvanishing square root and both primitives. -/
theorem root_and_primitives {q : ℂ → ℂ} (hq : MeromorphicOn q U)
    (ho : ∀ z ∈ U, meromorphicOrderAt q z = 0) :
    ∃ f F₁ F₂ h, AnalyticOnNhd ℂ f U ∧ (∀ z ∈ U, f z ≠ 0) ∧
      (∀ z ∈ U, (fun w => f w ^ 2) =ᶠ[𝓝[≠] z] q) ∧ PrimitiveData f F₁ F₂ h := by
  obtain ⟨ha,hn,he⟩ := toMeromorphicNFOn_analytic_ne_zero_of_order_zero hq ho
  obtain ⟨f,hf,hs⟩ := exists_analyticOnNhd_sq_eq upperHalfPlaneSet_isSimplyConnected
    isOpen_upperHalfPlaneSet ha hn
  obtain ⟨F₁,F₂,h,hh⟩ := primitives hf.differentiableOn
  refine ⟨f,F₁,F₂,h,hf,?_,?_,hh⟩
  · intro z hz hh'
    apply hn z hz
    rw [← hs z, hh', zero_pow (by decide : 2 ≠ 0)]
  · intro z hz
    filter_upwards [he z hz] with w hw
    exact (hs w).trans hw

/-- No change of integration constants makes the projected section identically zero.
This is the differential part of the compactness argument for nontrivial periods. -/
theorem PrimitiveData.nonzero_projection {f F₁ F₂ h : ℂ → ℂ} (P : PrimitiveData f F₁ F₂ h)
    (hn : ∀ z ∈ U, f z ≠ 0) (a b : ℂ) :
    ∃ z ∈ U, (F₁ z + a - z * (F₂ z + b)) ^ 3 * f z ≠ 0 := by
  by_contra! he
  have hzero : ∀ z ∈ U, F₁ z + a - z * (F₂ z + b) = 0 := by
    intro z hz
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (he z hz)).resolve_right (hn z hz))
  have h₂ : ∀ z ∈ U, F₂ z + b = 0 := by
    intro z hz
    have hd := ((P.first z hz).add_const a).sub
      ((hasDerivAt_id z).mul ((P.second z hz).add_const b))
    have h0 : z * f z - (1 * (F₂ z + b) + z * f z) = 0 := by
      apply hd.unique
      apply (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      exact hzero w hw
    linear_combination -h0
  have hz : Complex.I ∈ U := by change 0 < Complex.I.im; simp
  apply hn _ hz
  apply ((P.second _ hz).add_const b).unique
  apply (hasDerivAt_const Complex.I (0 : ℂ)).congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  exact h₂ w hw

/-- A marked unramified coordinate, allowing simple poles away from the six
omitted values. This records local hypotheses, not a uniformization theorem. -/
def Marked (T : ℂ → ℂ) (a : Fin 6 → ℂ) : Prop :=
  ∀ z ∈ U, (AnalyticAt ℂ T z ∧ deriv T z ≠ 0 ∧ ∀ i, T z ≠ a i) ∨
    (MeromorphicAt T z ∧ meromorphicOrderAt T z = ((-1 : ℤ) : WithTop ℤ))

def cubic (T : ℂ → ℂ) (a : Fin 6 → ℂ) : ℂ → ℂ :=
  (deriv T)^3 / ∏ i, (T + fun _ => -a i)

private lemma unit_order {g : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    meromorphicOrderAt g z = 0 := by
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
  rfl

theorem Marked.cubic_order {T : ℂ → ℂ} {a : Fin 6 → ℂ} (h : Marked T a)
    (z : ℂ) (hz : z ∈ U) :
    MeromorphicAt (cubic T a) z ∧ meromorphicOrderAt (cubic T a) z = 0 := by
  have hT : MeromorphicAt T z := (h z hz).elim (fun hc => hc.1.meromorphicAt) And.left
  have hd (i : Fin 6) (_ : i ∈ Finset.univ) :
      MeromorphicAt (T + fun _ => -a i) z := hT.add analyticAt_const.meromorphicAt
  have hprod := MeromorphicAt.prod hd
  have hn : MeromorphicAt ((deriv T)^3) z := hT.deriv.pow 3
  refine ⟨hn.div hprod, ?_⟩
  rw [cubic, meromorphicOrderAt_div hn hprod, meromorphicOrderAt_pow hT.deriv,
    meromorphicOrderAt_prod hd]
  rcases h z hz with ⟨ha,hne,hom⟩ | ⟨_,hp⟩
  · have ho (i : Fin 6) : meromorphicOrderAt (T + fun _ => -a i) z = 0 := by
      apply unit_order (ha.add analyticAt_const)
      simpa [sub_eq_add_neg] using sub_ne_zero.mpr (hom i)
    simp [unit_order ha.deriv hne, ho]
  · have ho (i : Fin 6) : meromorphicOrderAt (T + fun _ => -a i) z = ((-1 : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_add_eq_left_of_lt analyticAt_const.meromorphicAt, hp]
      rw [hp, meromorphicOrderAt_const]
      split <;> decide +kernel
    have hd' := meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hp
    simp only [hd', ho, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide +kernel

/-- The existence of a marked coordinate suffices for the analytic part on the
universal cover. No modular transformation law is assumed or concluded here. -/
theorem Marked.exists_primitives {T : ℂ → ℂ} {a : Fin 6 → ℂ} (hT : Marked T a) :
    ∃ f F₁ F₂ h, AnalyticOnNhd ℂ f U ∧ (∀ z ∈ U, f z ≠ 0) ∧
      (∀ z ∈ U, (fun w => f w ^ 2) =ᶠ[𝓝[≠] z] cubic T a) ∧ PrimitiveData f F₁ F₂ h := by
  exact root_and_primitives (fun z hz => (hT.cubic_order z hz).1)
    (fun z hz => (hT.cubic_order z hz).2)

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Marked.exists_primitives
#print axioms S3xS3.Analysis.PrimitiveData.nonzero_projection
