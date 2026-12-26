module
public import WideRelations

/-! A uniform bound on the residual integer using the four products. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

theorem small_mul {T : Type*} [TopologicalSpace T] {a f : T → ℂ} {x : T}
    (ha : ContinuousAt a x) (hn : a x ≠ 0) (hs : ‖a x‖ < 1) (hf : ContinuousAt f x) :
    ∃ N : ℤ, ∀ᶠ z in 𝓝 x, ∀ m : ℤ, N ≤ m → ‖a z‖ ^ m * ‖f z‖ < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hs).mul_const ‖f x‖
  obtain ⟨n,he⟩ := (ht.eventually_lt tendsto_const_nhds
    (show (0 : ℝ) * ‖f x‖ < 1 by simp)).exists
  refine ⟨n,?_⟩
  filter_upwards [ha.norm.eventually_lt continuousAt_const hs,ha.eventually_ne hn,
    ((ha.norm.pow n).mul hf.norm).eventually_lt continuousAt_const he] with z hz hz' h m hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (zpow_right_anti₀
    (norm_pos_iff.mpr hz') hz.le hm) (norm_nonneg _)) (by change ‖a z‖ ^ (n:ℤ) * ‖f z‖ < 1; rw [zpow_natCast]; exact h)

namespace Wide
def orient (i : Bool) (m : ℤ) := if i then -m else m

theorem orient_flip (i m) : orient (!i) m = -orient i m := by cases i <;> simp [orient]

namespace Angle
variable {S : Six} (θ : Angle S)

def shrink (i : Bool) (q : ℂ) := if i then (θ.β q)⁻¹ else θ.α q

theorem shrink_cont (i) : ContinuousAt (θ.shrink i) 0 := by
  cases i
  · exact θ.α_hol.continuousAt
  · exact θ.β_hol.continuousAt.inv₀ (θ.β_ne _)

theorem shrink_ne (i q) : θ.shrink i q ≠ 0 := by
  cases i
  · exact θ.α_ne _
  · exact inv_ne_zero (θ.β_ne _)

theorem shrink_lt (i) : ‖θ.shrink i 0‖ < 1 := by
  cases i
  · exact θ.small
  · change ‖(θ.β 0)⁻¹‖ < 1
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ θ.large

theorem norm_factor (i k m q) : ‖θ.factor i k m q‖ = ‖θ.shrink i q‖ ^ orient i m := by
  cases i <;> simp [factor,A,B,shrink,orient,norm_zpow,zpow_neg]

theorem bound {x y : ComplexModel} (hz : node x = 0) (hx : x 2 ≠ 0) (hy : y 2 ≠ 0)
    (i c : Bool) : ∃ N : ℤ, ∀ᶠ p in 𝓝 (x,y), ∀ k m l : ℤ,
      θ.Link i c k m l p → node p.1 ≠ 0 → m ∈ Set.Icc (-N) N := by
  let q := fun p : Pair3 => node p.1
  have hq : ContinuousAt q (x,y) := (node_cont.comp continuous_fst).continuousAt
  have hz' : q (x,y) = 0 := hz
  have ha (j) : ContinuousAt (θ.shrink j ∘ q) (x,y) :=
    ContinuousAt.comp (show ContinuousAt (θ.shrink j) (q (x,y)) by rw [hz']; exact θ.shrink_cont j) hq
  have hb (j) : ‖(θ.shrink j ∘ q) (x,y)‖ < 1 := by
    rw [Function.comp_apply,hz']; exact θ.shrink_lt j
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := products_cont c hx hy
  obtain ⟨N₁,h₁⟩ := small_mul (ha i) (θ.shrink_ne _ _) (hb _) hp₁
  obtain ⟨N₂,h₂⟩ := small_mul (ha i) (θ.shrink_ne _ _) (hb _) hp₂
  obtain ⟨N₃,h₃⟩ := small_mul (ha (!i)) (θ.shrink_ne _ _) (hb _) hp₃
  obtain ⟨N₄,h₄⟩ := small_mul (ha (!i)) (θ.shrink_ne _ _) (hb _) hp₄
  let N := max (max N₁ N₂) (max N₃ N₄)
  refine ⟨N,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,hq.norm.eventually_lt continuousAt_const
    (show ‖q (x,y)‖ < 1 by simp [hz']),
    (((ev_cont 2).comp continuous_fst).continuousAt (x := (x,y))).eventually_ne hx,
    (((ev_cont 2).comp continuous_snd).continuousAt (x := (x,y))).eventually_ne hy] with
    p h₁' h₂' h₃' h₄' hq' hx' hy' k m l hl hn
  obtain ⟨he₁,he₂,he₃,he₄⟩ :=
    Rel.products hl hn hx' hy' (θ.factor_ne _ _ _ _) (θ.factor_ne _ _ _ _)
  have hu : orient i m < N := by
    by_contra! h
    have ht₁ : ‖node p.1 ^ (1-l)‖ < 1 := by
      rw [← he₁,norm_mul,θ.norm_factor]
      exact h₁' _ (by unfold N at h; omega)
    have ht₄ : ‖node p.1 ^ l‖ < 1 := by
      rw [← he₄,div_eq_inv_mul,norm_mul,norm_inv,θ.norm_factor,orient_flip,zpow_neg,inv_inv]
      exact h₄' _ (by unfold N at h; omega)
    have := small_power hn hq' ht₁
    have := small_power hn hq' ht₄
    omega
  have hv : -orient i m < N := by
    by_contra! h
    have ht₂ : ‖node p.1 ^ (l+(1-shift c))‖ < 1 := by
      rw [← he₂,div_eq_inv_mul,norm_mul,norm_inv,θ.norm_factor,← zpow_neg]
      exact h₂' _ (by unfold N at h; omega)
    have ht₃ : ‖node p.1 ^ (shift c-l)‖ < 1 := by
      rw [← he₃,norm_mul,θ.norm_factor,orient_flip]
      exact h₃' _ (by unfold N at h; omega)
    have := small_power hn hq' ht₂
    have := small_power hn hq' ht₃
    omega
  cases i <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] at hu hv <;>
    constructor <;> omega


theorem factor_cont (i k m) {x y : ComplexModel} (hz : node x = 0) :
    ContinuousAt (fun p : Pair3 => θ.factor i k m (node p.1)) (x,y) :=
  (show ContinuousAt (θ.factor i k m) (node x) by
    rw [hz]; exact (θ.factor_hol i k m).continuousAt).tendsto.comp ((node_cont.comp continuous_fst).tendsto (x,y))

theorem exponent {x y : ComplexModel} (hz : node x = 0) (hx : x 2 ≠ 0) (hy : y 2 ≠ 0)
    (i c : Bool) (k m : ℤ) : ∀ᶠ p in 𝓝 (x,y), ∀ l : ℤ, θ.Link i c k m l p →
      node p.1 ≠ 0 → l ∈ Set.Icc (0 : ℤ) (shift c) := by
  have hq := (node_cont.comp continuous_fst).continuousAt (x := (x,y))
  have hb := θ.factor_cont (!i) k m (y := y) hz
  obtain ⟨_,_,hp₃,hp₄⟩ := products_cont c hx hy
  have ht₃ := hq.mul (hb.mul hp₃)
  have ht₄ := hq.mul (hp₄.div hb (θ.factor_ne _ _ _ _))
  filter_upwards [ht₃.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [hz]),
    ht₄.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [hz]),
    hq.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [hz]),
    (((ev_cont 2).comp continuous_fst).continuousAt (x := (x,y))).eventually_ne hx,
    (((ev_cont 2).comp continuous_snd).continuousAt (x := (x,y))).eventually_ne hy]
    with p h₃ h₄ hq' hx' hy' l hl hn
  obtain ⟨_,_,he₃,he₄⟩ :=
    Rel.products hl hn hx' hy' (θ.factor_ne _ _ _ _) (θ.factor_ne _ _ _ _)
  have hu : ‖node p.1 ^ (1+(shift c-l))‖ < 1 := by
    rw [zpow_add₀ hn,zpow_one,← he₃]; exact h₃
  have hv : ‖node p.1 ^ (1+l)‖ < 1 := by
    rw [zpow_add₀ hn,zpow_one,← he₄]; exact h₄
  have := small_power hn hq' hu
  have := small_power hn hq' hv
  constructor <;> omega

theorem cluster (D : S.Disc 5) (i c : Bool) {x y} (hx : x ∈ (θ.patch D i).domain)
    (hy : y ∈ (θ.patch D (target i c)).domain) (hz : node x = 0)
    {P : Pair3 → Prop}
    (h : ∃ᶠ p in 𝓝 (x,y), (θ.patch D i).Over (θ.patch D (target i c)) p ∧ P p) :
    ∃ k m l : ℤ, l ∈ Set.Icc (0 : ℤ) (shift c) ∧
      ∃ᶠ p in 𝓝 (x,y), θ.Link i c k m l p ∧ node p.1 ≠ 0 ∧ P p := by
  obtain ⟨N,hN⟩ := θ.bound hz hx.2 hy.2 i c
  have hk : ∃ᶠ p in 𝓝 (x,y), ∃ k ∈ Set.Ico (0 : ℤ) 19, ∃ m ∈ Set.Icc (-N) N,
      ∃ l, θ.Link i c k m l p ∧ node p.1 ≠ 0 ∧ P p := by
    apply h.mp
    filter_upwards [hN,((θ.patch D i).isOpen.prod (θ.patch D (target i c)).isOpen).eventually_mem
      (show (x,y) ∈ _ ×ˢ _ from ⟨hx,hy⟩)] with p hb hp ho
    obtain ⟨k,hk,m,l,hl⟩ :=
      (θ.over_iff D i c hp.1 hp.2 ho.1.1 ho.1.2.1).mp ho.1
    exact ⟨k,hk,m,hb _ _ _ hl ho.1.1,l,hl,ho.1.1,ho.2⟩
  obtain ⟨k,_,hk'⟩ := (Set.finite_Ico _ _).frequently_exists.mp hk
  obtain ⟨m,_,hm⟩ := (Set.finite_Icc _ _).frequently_exists.mp hk'
  refine ⟨k,m,?_⟩
  apply (Set.finite_Icc _ _).frequently_exists.mp
  apply hm.mp
  filter_upwards [θ.exponent hz hx.2 hy.2 i c k m] with p hp h'
  obtain ⟨l,hl⟩ := h'
  exact ⟨l,hp _ hl.1 hl.2.1,hl⟩

end Angle
end Wide

end S3xS3.Analysis

#print axioms S3xS3.Analysis.small_mul
#print axioms S3xS3.Analysis.Wide.Angle.bound
#print axioms S3xS3.Analysis.Wide.Angle.exponent
#print axioms S3xS3.Analysis.Wide.Angle.cluster
