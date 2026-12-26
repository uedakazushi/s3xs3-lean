module
public import Nodal

/-! Near the nodal divisor only the identical chart and its two neighbours can meet. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

theorem real_cast_local {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x}
    (hf : ContinuousAt f x) : ∀ᶠ z in 𝓝 x, ∀ i : ℤ, f z = i → f x = i := by
  let s := {i : ℤ | f x ≠ i}
  have hc := Real.isClosedEmbedding_intCast.isClosedMap s (isClosed_discrete _)
  have hx : f x ∈ (((↑) : ℤ → ℝ) '' s)ᶜ := by
    rintro ⟨i,hi,he⟩
    exact hi he.symm
  filter_upwards [hf.eventually (hc.isOpen_compl.eventually_mem hx)] with z hz i hi
  by_contra hh
  exact hz ⟨i,hh,hi.symm⟩

theorem freeze_int {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x} (hf : ContinuousAt f x)
    {P : ℤ → X → Prop} (h : ∃ᶠ z in 𝓝 x, ∃ i : ℤ, f z = i ∧ P i z) :
    ∃ i : ℤ, f x = i ∧ ∃ᶠ z in 𝓝 x, P i z := by
  have h' := h.and_eventually (real_cast_local hf)
  obtain ⟨z,⟨i,hi,_⟩,hz⟩ := h'.exists
  refine ⟨i,hz i hi,h'.mono ?_⟩
  rintro y ⟨⟨j,hj,hp⟩,hy⟩
  exact (Int.cast_injective (α := ℝ) ((hy _ hj).symm.trans (hz _ hi))) ▸ hp

theorem freeze_shift {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x} (hf : ContinuousAt f x)
    {τ : ℂ} (hτ : τ.im ≠ 0)
    {P : ℤ → ℤ → X → Prop} (h : ∃ᶠ z in 𝓝 x, ∃ m n : ℤ, f z = m+n*τ ∧ P m n z) :
    ∃ m n : ℤ, ∃ᶠ z in 𝓝 x, f z = m+n*τ ∧ P m n z := by
  have hi : ContinuousAt (fun z => (f z).im / τ.im) x :=
    (Complex.continuous_im.continuousAt.comp hf).div_const _
  obtain ⟨n,_,hn⟩ := freeze_int hi (P := fun n z => ∃ m : ℤ, f z = m+(n:ℂ)*τ ∧ P m n z) (by
    apply h.mono
    rintro z ⟨m,n,he,hz⟩
    exact ⟨n,by simp [he,hτ],m,he,hz⟩)
  have hr : ContinuousAt (fun z => (f z - n*τ).re) x :=
    Complex.continuous_re.continuousAt.comp (hf.sub continuousAt_const)
  obtain ⟨m,_,hm⟩ := freeze_int hr (P := fun m z => f z = m+(n:ℂ)*τ ∧ P m n z) (by
    apply hn.mono
    rintro z ⟨m,he,hz⟩
    exact ⟨m,by rw [he,add_sub_cancel_right,Complex.intCast_re],he,hz⟩)
  exact ⟨m,n,hm⟩

theorem small_power {q : ℂ} (hn : q ≠ 0) (hq : ‖q‖ < 1) {l : ℤ} (h : ‖q ^ l‖ < 1) :
    0 < l := by
  rw [norm_zpow] at h
  by_contra! h'
  exact h.not_ge (one_le_zpow_of_nonpos₀ (norm_pos_iff.mpr hn) hq.le h')

theorem power_bound {a q v : ℂ} {l : ℤ} (hn : q ≠ 0) (hq : ‖q‖ < 1)
    (he : a * q ^ l = v) (hv : v ≠ 0) (hb : ‖q * (a/v)‖ < 1) : l ≤ 0 := by
  have hh : q * (a/v) = q ^ (1-l) := by
    rw [zpow_sub₀ hn,zpow_one,← he]
    have ha : a ≠ 0 := left_ne_zero_of_mul (he ▸ hv)
    field_simp
  rw [hh] at hb
  have := small_power hn hq hb
  omega

theorem node_power_bound {x y : ComplexModel} {a : ℂ} {l : ℤ}
    (hn : node x ≠ 0) (hq : ‖node x‖ < 1) (he : node x = node y)
    (h : y 0 = a * node x ^ l * x 0) (ha : a ≠ 0)
    (h₁ : ‖node x * (a * x 0 * y 1)‖ < 1)
    (h₂ : ‖node x * (y 0 * x 1 / a)‖ < 1) : l ∈ Set.Icc (-1 : ℤ) 1 := by
  have h₃ : node x * (a * x 0 * y 1) = node x ^ (2-l) := by
    rw [zpow_sub₀ hn,zpow_ofNat]
    apply (eq_div_iff (zpow_ne_zero _ hn)).mpr
    calc
      _ = node x * (y 0 * y 1) := by rw [h]; ring
      _ = node x ^ 2 := by rw [pow_two,he]; rfl
  have h₄ : node x * (y 0 * x 1 / a) = node x ^ (2+l) := by
    rw [zpow_add₀ hn,zpow_ofNat,h]
    field_simp
    unfold node
    ring
  rw [h₃] at h₁
  rw [h₄] at h₂
  have := small_power hn hq h₁
  have := small_power hn hq h₂
  constructor <;> omega

namespace Six.Disc
variable {S : Six} {j : Fin 6} (D : S.Disc j)

theorem mult_hol (n : ℤ) {q} (h : q ∈ Metric.ball 0 D.r) :
    AnalyticAt ℂ (multiplier (S := S) (j := j) n) q :=
  (E_hol _).comp (analyticAt_const.mul (D.hol _ h).2.2.2.2)

def Link (_D : S.Disc j) (m n l : ℤ) (p : Pair3) :=
  node p.1 = node p.2 ∧ p.2 2 = p.1 2 + (m+n*S.τ) ∧
    p.2 0 = multiplier (S := S) (j := j) n (node p.1) * node p.1 ^ l * p.1 0


theorem cluster (hw : width j = 1) {x y : ComplexModel}
    (hx : x ∈ D.nodal.domain) (hy : y ∈ D.nodal.domain) (hz : node x = 0)
    {P : Pair3 → Prop} (h : ∃ᶠ p in 𝓝 (x,y), D.nodal.Over D.nodal p ∧ P p) :
    ∃ m n l : ℤ, l ∈ Set.Icc (-1 : ℤ) 1 ∧
      ∃ᶠ p in 𝓝 (x,y), D.Link m n l p ∧ node p.1 ≠ 0 ∧ P p := by
  let f := fun p : Pair3 => p.2 2 - p.1 2
  have hf : ContinuousAt f (x,y) := (((ev_cont 2).comp continuous_snd).sub
    ((ev_cont 2).comp continuous_fst)).continuousAt
  have hh : ∃ᶠ p in 𝓝 (x,y), ∃ m n : ℤ, f p = m+n*S.τ ∧
      (∃ l, D.Link m n l p) ∧ node p.1 ≠ 0 ∧ P p := by
    apply h.mp
    filter_upwards [(D.nodal.isOpen.prod D.nodal.isOpen).eventually_mem
      (show (x,y) ∈ D.nodal.domain ×ˢ D.nodal.domain from ⟨hx,hy⟩)] with p hp ho
    obtain ⟨he,m,n,l,h₁,h₂⟩ :=
      (D.simple_eq hw hp.1 hp.2 ho.1.1 ho.1.2.1).mp ho.1.2.2
    exact ⟨m,n,by unfold f; rw [h₁,add_sub_cancel_left],⟨l,he,h₁,h₂⟩,ho.1.1,ho.2⟩
  obtain ⟨m,n,hm⟩ := freeze_shift hf S.τ_im hh
  let a := fun p : Pair3 => multiplier (S := S) (j := j) n (node p.1)
  let q := fun p : Pair3 => node p.1
  have hq : ContinuousAt q (x,y) := (node_cont.comp continuous_fst).continuousAt
  have ha : ContinuousAt a (x,y) := (D.mult_hol n (q := q (x,y)) hx).continuousAt.comp hq
  have han : a (x,y) ≠ 0 := E_ne _
  have hqz : q (x,y) = 0 := hz
  have h₁ := hq.mul ((ha.mul ((ev_cont 0).comp continuous_fst).continuousAt).mul
    ((ev_cont 1).comp continuous_snd).continuousAt)
  have h₂ := hq.mul ((((ev_cont 0).comp continuous_snd).continuousAt.mul
    ((ev_cont 1).comp continuous_fst).continuousAt).div ha han)
  refine ⟨m,n,?_⟩
  apply (Set.finite_Icc _ _).frequently_exists.mp
  apply hm.mp
  filter_upwards [hq.norm.eventually_lt continuousAt_const (show ‖q (x,y)‖ < 1 by simp [hqz]),
    h₁.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [hqz]),
    h₂.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [hqz])] with
    p hb hb₁ hb₂ hp
  obtain ⟨_,⟨l,hl⟩,hn,hp'⟩ := hp
  exact ⟨l,node_power_bound hn hb hl.1 hl.2.2 (E_ne _) hb₁ hb₂,hl,hn,hp'⟩

end Six.Disc

end S3xS3.Analysis

#print axioms S3xS3.Analysis.freeze_shift
#print axioms S3xS3.Analysis.node_power_bound
#print axioms S3xS3.Analysis.Six.Disc.cluster
