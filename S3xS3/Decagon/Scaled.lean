module
public import S3xS3.Decagon.Cover
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Removing both elliptic ramifications by retaining a scale

Over the complement of the discriminant, the map (x,s) ↦ (s² A(x), s³ B(x))
is an ordinary covering. Its first coordinate on the source projects to the
Schütt–Top pencil. Over the two elliptic fibres, the extra coordinate
distinguishes three or two lifts of each root respectively.
-/

@[expose] public section
noncomputable section
namespace S3xS3.Decagon.Belyi
open Set Polynomial Topology

abbrev Pair := ℂ × ℂ

def scaled (z : Pair) : Pair := (z.2^2 * A.eval z.1, z.2^3 * B.eval z.1)
def delta (p : Pair) : ℂ := 4 * p.1^3 - p.2^2
def smooth : Set Pair := {p | delta p ≠ 0}
def invariant (p : Pair) := 4 * p.1^3 / delta p

theorem open_smooth : IsOpen smooth := isOpen_ne_fun (by unfold delta; fun_prop) continuous_const

theorem eval_P (x : ℂ) : P.eval x = 4 * A.eval x^3 := by simp [P]
theorem eval_Q (x : ℂ) : Q.eval x = 4 * A.eval x^3 - B.eval x^2 := by
  rw [denominator,eval_sub,eval_P,eval_pow]

theorem delta_scaled (z : Pair) : delta (scaled z) = z.2^6 * Q.eval z.1 := by
  rw [eval_Q]
  unfold delta scaled
  dsimp
  ring

theorem scaled_mem {z : Pair} : scaled z ∈ smooth ↔ z.2 ≠ 0 ∧ D.eval z.1 ≠ 0 := by
  change delta (scaled z) ≠ 0 ↔ _
  simp [delta_scaled,Q]

theorem invariant_scaled {z : Pair} (hz : scaled z ∈ smooth) :
    invariant (scaled z) = J z.1 := by
  obtain ⟨hs,hd⟩ := scaled_mem.mp hz
  rw [invariant,delta_scaled,J,eval_P]
  change 4 * (z.2^2 * A.eval z.1)^3 / _ = _
  field_simp [Q_ne hd]

theorem regular_invariant {p : Pair} (h : p ∈ smooth) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) :
    invariant p ∈ regular := by
  have hd : delta p ≠ 0 := h
  rw [regular_iff,invariant]
  refine ⟨div_ne_zero (by simp [hu]) hd, ?_⟩
  rw [Ne,div_eq_one_iff_eq hd]
  intro he
  apply pow_ne_zero 2 hv
  unfold delta at he
  linear_combination he

theorem unique_scale {p : Pair} (h : p ∈ smooth) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0)
    {x : ℂ} (hx : J x = invariant p) :
    ∃! s, scaled (x,s) = p := by
  have hr : J x ∈ regular := hx.symm ▸ regular_invariant h hu hv
  obtain ⟨hd,hne⟩ := regular_point hr
  have ha : A.eval x ≠ 0 := fun he => hne ((critical_iff hd).2 (.inl he))
  have hb : B.eval x ≠ 0 := fun he => hne ((critical_iff hd).2 (.inr he))
  rw [J,invariant,div_eq_div_iff (Q_ne hd) (show delta p ≠ 0 from h),eval_P,eval_Q,delta] at hx
  have H : A.eval x^3 * p.2^2 = p.1^3 * B.eval x^2 := by linear_combination -hx / 4
  refine ⟨A.eval x * p.2 / (B.eval x * p.1), ?_, ?_⟩
  · apply Prod.ext
    · simp only [scaled]
      field_simp
      linear_combination H
    · simp only [scaled]
      field_simp
      linear_combination H
  · intro s he
    rw [eq_div_iff (mul_ne_zero hb hu), ← he]
    simp only [scaled]
    ring

def regularEquiv {p : Pair} (h : p ∈ smooth) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) :
    (scaled ⁻¹' {p}) ≃ (J ⁻¹' {invariant p}) := by
  let proj : (scaled ⁻¹' {p}) → (J ⁻¹' {invariant p}) := fun z => ⟨z.val.1,by
    have he : scaled z.val = p := z.property
    exact (invariant_scaled (he.symm ▸ h)).symm.trans (congrArg invariant he)⟩
  apply Equiv.ofBijective proj
  constructor
  · rintro ⟨⟨x,s⟩,hs⟩ ⟨⟨y,t⟩,ht⟩ he
    obtain rfl : x = y := congrArg Subtype.val he
    have hx : J x = invariant p := (proj ⟨(x,s),hs⟩).property
    exact Subtype.ext (Prod.ext rfl ((unique_scale h hu hv hx).unique hs ht))
  · rintro ⟨x,hx⟩
    obtain ⟨s,hs,-⟩ := unique_scale h hu hv hx
    exact ⟨⟨(x,s),hs⟩,rfl⟩

theorem card_pow {n : ℕ} (hn : 0 < n) {v : ℂ} (hv : v ≠ 0) :
    Nat.card {s : ℂ | s ^ n = v} = n := by
  have hdeg : (X ^ n - C v).natDegree = n := natDegree_X_pow_sub_C
  have hp : X ^ n - C v ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hdeg
    exact hn.ne hdeg
  have hs : (X ^ n - C v).roots.Nodup := by
    apply simple_roots
    intro x hx
    simp only [eval_sub, eval_pow, eval_X,eval_C,sub_eq_zero] at hx
    have hxn : x ≠ 0 := by
      rintro rfl
      exact hv (hx.symm.trans (zero_pow hn.ne'))
    simp [derivative_X_pow,hxn,hn.ne']
  have he : {s : ℂ | s ^ n = v} = {s : ℂ | (X ^ n - C v).eval s = 0} := by
    ext
    simp [sub_eq_zero]
  rw [he,card_zeroes hp hs,hdeg]

private theorem card_sigma {α : Type*} {β : α → Type*} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ha : Nat.card α = m) (hb : ∀ x, Nat.card (β x) = n) :
    Nat.card (Σ x, β x) = m*n := by
  have : Finite α := Nat.finite_of_card_ne_zero (ha.trans_ne hm.ne')
  let _ := Fintype.ofFinite α
  have : ∀ x, Finite (β x) := fun x => Nat.finite_of_card_ne_zero ((hb x).trans_ne hn.ne')
  rw [Nat.card_sigma, ← ha, Nat.card_eq_fintype_card]
  simp [hb]

theorem card_zero_A : Nat.card {x : ℂ | A.eval x = 0} = 8 := by
  have ha : A ≠ 0 := by intro h; have := degree_A; simp [h] at this
  rw [card_zeroes ha root_counts.1.1,degree_A]

theorem card_zero_B : Nat.card {x : ℂ | B.eval x = 0} = 12 := by
  have hb : B ≠ 0 := by intro h; have := degree_B; simp [h] at this
  rw [card_zeroes hb root_counts.2.1.1,degree_B]

theorem card_zero_D : Nat.card {x : ℂ | D.eval x = 0} = 5 := by
  have hd : D ≠ 0 := by intro h; have := degree_D; simp [h] at this
  rw [card_zeroes hd root_counts.2.2.1,degree_D]

theorem card_three {v : ℂ} (hv : v ≠ 0) : Nat.card (scaled ⁻¹' {(0,v)}) = 24 := by
  let e : (scaled ⁻¹' {(0,v)}) ≃
      (Σ x : {x : ℂ | A.eval x = 0}, {s : ℂ | s^3 = v / B.eval x.val}) :=
    { toFun := fun z => by
        have h : scaled z.val = (0,v) := z.2
        simp only [scaled,Prod.mk.injEq] at h
        have hs : z.val.2 ≠ 0 := by intro he; simp [he,Ne.symm hv] at h
        have ha := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero _ hs)
        exact ⟨⟨_,ha⟩,z.val.2,(eq_div_iff (simple_A ha).2.1).mpr h.2⟩
      invFun := fun ⟨x,s⟩ => ⟨(x,s),Prod.ext
        (show s.val^2 * A.eval x.val = 0 by rw [x.2,mul_zero])
        ((eq_div_iff (simple_A x.2).2.1).mp s.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact card_sigma (by decide : 0 < 8) (by decide : 0 < 3) card_zero_A
    (fun x => card_pow (by decide) (div_ne_zero hv (simple_A x.2).2.1))

theorem card_two {u : ℂ} (hu : u ≠ 0) : Nat.card (scaled ⁻¹' {(u,0)}) = 24 := by
  let e : (scaled ⁻¹' {(u,0)}) ≃
      (Σ x : {x : ℂ | B.eval x = 0}, {s : ℂ | s^2 = u / A.eval x.val}) :=
    { toFun := fun z => by
        have h : scaled z.val = (u,0) := z.2
        simp only [scaled,Prod.mk.injEq] at h
        have hs : z.val.2 ≠ 0 := by intro he; simp [he,Ne.symm hu] at h
        have hb := (mul_eq_zero.mp h.2).resolve_left (pow_ne_zero _ hs)
        exact ⟨⟨_,hb⟩,z.val.2,(eq_div_iff (simple_B hb).2.1).mpr h.1⟩
      invFun := fun ⟨x,s⟩ => ⟨(x,s),Prod.ext
        ((eq_div_iff (simple_B x.2).2.1).mp s.2)
        (show s.val^3 * B.eval x.val = 0 by rw [x.2,mul_zero])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact card_sigma (by decide : 0 < 12) (by decide : 0 < 2) card_zero_B
    (fun x => card_pow (by decide) (div_ne_zero hu (simple_B x.2).2.1))

theorem scaled_card {p : Pair} (h : p ∈ smooth) : Nat.card (scaled ⁻¹' {p}) = 24 := by
  rcases p with ⟨u,v⟩
  by_cases hu : u = 0
  · subst u
    apply card_three
    intro he
    simp [smooth,delta,he] at h
  by_cases hv : v = 0
  · subst v
    exact card_two hu
  exact (Nat.card_congr (regularEquiv h hu hv)).trans (regular_card (regular_invariant h hu hv))

private theorem nonsingular (x s a b : ℂ) (hs : s ≠ 0)
    (h₁ : s^2 * ((derivative A).eval x * a) + A.eval x * (2*s*b) = 0)
    (h₂ : s^3 * ((derivative B).eval x * a) + B.eval x * (3*s^2*b) = 0) :
    a = 0 ∧ b = 0 := by
  constructor
  · have ha : 1026*s^3*a = 0 := by
      linear_combination 3*s*B.eval x*h₁ - 2*A.eval x*h₂ - s^3*a*wronskian_eval x
    simpa [hs] using ha
  · have hb : 1026*s^2*b = 0 := by
      linear_combination (derivative A).eval x*h₂ - s*(derivative B).eval x*h₁ -
        s^2*b*wronskian_eval x
    simpa [hs] using hb

/-- The determinant equals 1026 s⁴ even above an elliptic value. -/
theorem scaled_inverse {z : Pair} (hs : z.2 ≠ 0) :
    ∃ L : Pair ≃L[ℂ] Pair, HasStrictFDerivAt scaled L.toContinuousLinearMap z := by
  let fst := ContinuousLinearMap.fst ℂ ℂ ℂ
  let snd := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hA := (A.hasStrictDerivAt z.1).comp_hasStrictFDerivAt z fst.hasStrictFDerivAt
  have hB := (B.hasStrictDerivAt z.1).comp_hasStrictFDerivAt z fst.hasStrictFDerivAt
  have h := ((snd.hasStrictFDerivAt.pow 2).mul hA).prodMk ((snd.hasStrictFDerivAt.pow 3).mul hB)
  suffices ∀ L : Pair →L[ℂ] Pair, HasStrictFDerivAt scaled L z →
      (∀ a, (L a).1 = z.2^2 * ((derivative A).eval z.1 * a.1) + A.eval z.1 * (2*z.2*a.2)) →
      (∀ a, (L a).2 = z.2^3 * ((derivative B).eval z.1 * a.1) + B.eval z.1 * (3*z.2^2*a.2)) →
      ∃ E : Pair ≃L[ℂ] Pair, HasStrictFDerivAt scaled E.toContinuousLinearMap z by
    apply this _ h <;> intro a <;> norm_num [fst,snd,nsmul_eq_mul]
  intro L hL h₁ h₂
  have hi : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    change L a = 0 at ha
    have h' := nonsingular z.1 z.2 a.1 a.2 hs (by rw [← h₁,ha]; rfl) (by rw [← h₂,ha]; rfl)
    exact Prod.ext h'.1 h'.2
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,hL⟩

theorem scaled_local : IsLocalHomeomorphOn scaled (scaled ⁻¹' smooth) := by
  intro z hz
  obtain ⟨L,hL⟩ := scaled_inverse (scaled_mem.mp hz).1
  exact ⟨hL.toOpenPartialHomeomorph scaled, hL.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem scaled_covering : IsCoveringMapOn scaled smooth :=
  covering_of_card open_smooth scaled_local (by decide : 0 < 24) fun _ => scaled_card

end S3xS3.Decagon.Belyi
