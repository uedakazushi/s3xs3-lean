module
public import S3xS3.Decagon.Scaled
public import Primitives
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import SphereSixComplex.Prerequisites.Periods.FuchsianModularParameterExistence
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.LinearCombination

/-!
# The modular lifts of the Schütt–Top pencil

Pull back the scaled covering along (E₄, 2 E₆) on the whole upper half-plane.
The extra coordinate keeps the sheets separate also above 0 and 1.
Ramanujan's differential equations and the polynomial Wronskian determine
the derivative of every lift, without cancelling any elliptic factor.
-/

@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Decagon.Belyi SphereSixComplex.Periods Filter
open UpperHalfPlane hiding J
open scoped Topology Manifold
local notation "U" => upperHalfPlaneSet
local notation "E4" => ModularForm.E₄
local notation "E6" => ModularForm.E₆

def eisenstein : C(ℍ,Pair) :=
  ⟨fun z => (E4 z, 2 * E6 z), (ModularFormClass.holo E4).continuous.prodMk
    (continuous_const.mul (ModularFormClass.holo E6).continuous)⟩

theorem delta_eisenstein (z : ℍ) :
    delta (eisenstein z) = 6912 * ModularForm.discriminant z := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  change 4 * E4 z ^ 3 - (2 * E6 z)^2 = _
  ring

theorem eisenstein_mem (z : ℍ) : eisenstein z ∈ smooth := by
  change delta (eisenstein z) ≠ 0
  rw [delta_eisenstein]
  exact mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero z)

theorem invariant_eisenstein (z : ℍ) :
    invariant (eisenstein z) = normalizedModularJCoordinate z := by
  rw [invariant,delta_eisenstein,normalizedModularJCoordinate,normalizedJ]
  change 4 * E4 z ^ 3 / _ = _
  ring

/-- A sheet is a global lift including its scale, with no chosen base point. -/
structure Sheet where
  lift : C(ℍ,Pair)
  equation : scaled ∘ lift = eisenstein

namespace Sheet

theorem eq (F : Sheet) (z : ℍ) : scaled (F.lift z) = eisenstein z := congrFun F.equation z

theorem mem (F : Sheet) (z : ℍ) : scaled (F.lift z) ∈ smooth := by
  rw [F.eq]
  exact eisenstein_mem z

def x (F : Sheet) (z : ℍ) : ℂ := (F.lift z).1
def s (F : Sheet) (z : ℍ) : ℂ := (F.lift z).2
def coord (F : Sheet) := F.x ∘ ofComplex
def scale (F : Sheet) := F.s ∘ ofComplex

theorem continuous_x (F : Sheet) : Continuous F.x := F.lift.continuous.fst
theorem continuous_s (F : Sheet) : Continuous F.s := F.lift.continuous.snd

@[simp] theorem coord_coe (F : Sheet) (z : ℍ) : F.coord z = F.x z := comp_ofComplex _ _
@[simp] theorem scale_coe (F : Sheet) (z : ℍ) : F.scale z = F.s z := comp_ofComplex _ _

theorem s_ne (F : Sheet) (z : ℍ) : F.s z ≠ 0 := (scaled_mem.mp (F.mem z)).1
theorem avoid (F : Sheet) (z : ℍ) : D.eval (F.x z) ≠ 0 := (scaled_mem.mp (F.mem z)).2
theorem j_eq (F : Sheet) (z : ℍ) : J (F.x z) = normalizedModularJCoordinate z := by
  change J (F.lift z).1 = _
  rw [← invariant_scaled (F.mem z), F.eq, invariant_eisenstein]

theorem four (F : Sheet) (z : ℍ) : F.s z^2 * A.eval (F.x z) = E4 z :=
  congrArg Prod.fst (F.eq z)
theorem six (F : Sheet) (z : ℍ) : F.s z^3 * B.eval (F.x z) = 2 * E6 z :=
  congrArg Prod.snd (F.eq z)

theorem lift_inj (z : ℍ) : Function.Injective (fun F : Sheet => F.lift z) := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩ he
  have hfg : f = g :=
    (scaled_covering.existsUnique_continuousMap_lifts eisenstein (a₀ := z)
      (e₀ := f z) (congrFun hf z) eisenstein_mem).unique ⟨rfl,hf⟩ ⟨he.symm,hg⟩
  subst g
  rfl

def evalEquiv (z : ℍ) : Sheet ≃ (scaled ⁻¹' {eisenstein z}) := by
  refine Equiv.ofBijective (fun F => ⟨F.lift z,F.eq z⟩) ⟨?_,?_⟩
  · exact fun _ _ h => lift_inj z (congrArg Subtype.val h)
  · intro e
    obtain ⟨f,⟨he,hf⟩,-⟩ := scaled_covering.existsUnique_continuousMap_lifts
      eisenstein (a₀ := z) (e₀ := e.val) e.property eisenstein_mem
    exact ⟨⟨f,hf⟩,Subtype.ext he⟩

theorem card : Nat.card Sheet = 24 :=
  (Nat.card_congr (evalEquiv UpperHalfPlane.I)).trans (scaled_card (eisenstein_mem _))

instance : Finite Sheet := Nat.finite_of_card_ne_zero (by rw [card]; decide)
instance : Nonempty Sheet := (Nat.card_pos_iff.mp (by rw [card]; decide : 0 < Nat.card Sheet)).1

/-- At a regular value the first coordinate alone specifies the sheet. -/
def atRegular (z : ℍ) (hz : normalizedModularJCoordinate z ∈ regular) :
    Sheet ≃ (J ⁻¹' {normalizedModularJCoordinate z}) := by
  refine Equiv.ofBijective (fun F => ⟨F.x z,F.j_eq z⟩) ?_
  have hi : Function.Injective (fun F : Sheet =>
      (⟨F.x z,F.j_eq z⟩ : J ⁻¹' {normalizedModularJCoordinate z})) := by
    intro F G he
    have he' : F.x z = G.x z := congrArg Subtype.val he
    have hr : J (F.x z) ∈ regular := (F.j_eq z).symm ▸ hz
    obtain ⟨hd,hj⟩ := regular_point hr
    have ha : A.eval (F.x z) ≠ 0 := fun h => hj ((critical_iff hd).2 (.inl h))
    have hb : B.eval (F.x z) ≠ 0 := fun h => hj ((critical_iff hd).2 (.inr h))
    have hu : (eisenstein z).1 ≠ 0 := by
      change E4 z ≠ 0
      rw [← F.four]
      exact mul_ne_zero (pow_ne_zero _ (F.s_ne z)) ha
    have hv : (eisenstein z).2 ≠ 0 := by
      change 2 * E6 z ≠ 0
      rw [← F.six]
      exact mul_ne_zero (pow_ne_zero _ (F.s_ne z)) hb
    exact (regularEquiv (eisenstein_mem z) hu hv).injective
      (a₁ := evalEquiv z F) (a₂ := evalEquiv z G) (Subtype.ext he') |>
        (evalEquiv z).injective
  have : Finite (J ⁻¹' {normalizedModularJCoordinate z}) :=
    Nat.finite_of_card_ne_zero (by rw [regular_card hz]; decide)
  exact hi.bijective_of_nat_card_le (by rw [card,regular_card hz])

theorem lift_diff (F : Sheet) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (F.lift ∘ ofComplex) z := by
  let w := ofComplex z
  have h₁ := UpperHalfPlane.mdifferentiableAt_iff.mp (ModularFormClass.holo E4 ⟨z,hz⟩)
  have h₂ := UpperHalfPlane.mdifferentiableAt_iff.mp (ModularFormClass.holo E6 ⟨z,hz⟩)
  have he : DifferentiableAt ℂ (eisenstein ∘ ofComplex) z := h₁.prodMk (h₂.const_mul 2)
  have hc : ContinuousAt (F.lift ∘ ofComplex) z :=
    F.lift.continuous.continuousAt.comp (mdifferentiableAt_ofComplex hz).continuousAt
  obtain ⟨L,hL⟩ := scaled_inverse (z := F.lift w) (F.s_ne w)
  have hd := hL.to_localInverse.hasFDerivAt.differentiableAt
  rw [F.eq] at hd
  apply (hd.comp z he).congr_of_eventuallyEq
  filter_upwards [hc.eventually hL.eventually_left_inverse] with u hu
  simpa only [Function.comp_apply, F.eq] using hu.symm

theorem analytic_coord (F : Sheet) : AnalyticOnNhd ℂ F.coord U :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (F.lift_diff hz).fst.differentiableWithinAt)
    isOpen_upperHalfPlaneSet

theorem analytic_scale (F : Sheet) : AnalyticOnNhd ℂ F.scale U :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (F.lift_diff hz).snd.differentiableWithinAt)
    isOpen_upperHalfPlaneSet

def kappa : ℂ := 2 * Real.pi * Complex.I

theorem kappa_ne : kappa ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem transverse (z : ℍ) :
    2 * (3 * deriv (E4 ∘ ofComplex) z * (2 * E6 z) -
      2 * E4 z * (2 * deriv (E6 ∘ ofComplex) z)) = kappa * delta (eisenstein z) := by
  have h₄ := congrFun Derivative.normalizedDerivOfComplex_E₄ z
  have h₆ := congrFun Derivative.normalizedDerivOfComplex_E₆ z
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at h₄ h₆
  have h₄' : deriv (E4 ∘ ofComplex) z = kappa * (3⁻¹ * (EisensteinSeries.E2 z * E4 z - E6 z)) :=
    by rw [← h₄]; exact (mul_inv_cancel_left₀ kappa_ne _).symm
  have h₆' : deriv (E6 ∘ ofComplex) z = kappa * (2⁻¹ * (EisensteinSeries.E2 z * E6 z - E4 z^2)) :=
    by rw [← h₆]; exact (mul_inv_cancel_left₀ kappa_ne _).symm
  rw [h₄',h₆']
  change _ = kappa * (4 * E4 z^3 - (2 * E6 z)^2)
  ring

private theorem solve_derivative (x s dx ds : ℂ) (hs : s ≠ 0)
    (h : 2 * (3 * (2*s*ds*A.eval x + s^2*((Polynomial.derivative A).eval x*dx)) *
        (s^3*B.eval x) -
        2 * (s^2*A.eval x)*(3*s^2*ds*B.eval x + s^3*((Polynomial.derivative B).eval x*dx))) =
        kappa * (s^6 * Q.eval x)) :
    dx = kappa / 2052 * s * Q.eval x := by
  apply mul_left_cancel₀ (show 2052*s^5 ≠ 0 by simp [hs])
  linear_combination h - 2*s^5*dx*wronskian_eval x

/-- The affine coordinate has no ramification on the upper half-plane. -/
theorem derivative (F : Sheet) (z : ℍ) :
    deriv F.coord z = kappa / 2052 * F.s z * Q.eval (F.x z) := by
  have h₁ := (F.analytic_coord z z.im_pos).differentiableAt.hasDerivAt
  have h₂ := (F.analytic_scale z z.im_pos).differentiableAt.hasDerivAt
  have h₄ := ((h₂.pow 2).mul ((A.hasDerivAt (F.coord z)).comp _ h₁)).deriv
  have h₆ := ((h₂.pow 3).mul ((B.hasDerivAt (F.coord z)).comp _ h₁)).deriv
  have he₄ : F.scale ^ 2 * ((fun u => A.eval u) ∘ F.coord) =
      E4 ∘ ofComplex := funext fun w => F.four (ofComplex w)
  have he₆ : F.scale ^ 3 * ((fun u => B.eval u) ∘ F.coord) =
      fun w => 2 * E6 (ofComplex w) := funext fun w => F.six (ofComplex w)
  have h₆d := ((UpperHalfPlane.mdifferentiableAt_iff.mp
    (ModularFormClass.holo E6 z)).hasDerivAt.const_mul 2).deriv
  rw [he₄] at h₄
  rw [he₆, show (fun w => 2 * E6 (ofComplex w)) = (fun w => 2 * (E6 ∘ ofComplex) w)
    from rfl,h₆d] at h₆
  norm_num only [Function.comp_apply, Pi.pow_apply, coord_coe, scale_coe, Nat.cast_ofNat,
    show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, pow_one] at h₄ h₆
  have h := transverse z
  rw [h₄,h₆, ← F.four, ← F.six, ← F.eq, delta_scaled] at h
  exact solve_derivative _ _ _ (deriv F.scale z) (F.s_ne z) h

theorem deriv_ne (F : Sheet) {w : ℂ} (hw : w ∈ U) : deriv F.coord w ≠ 0 := by
  let z : ℍ := ⟨w,hw⟩
  change deriv F.coord z ≠ 0
  rw [F.derivative]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero kappa_ne (by norm_num)) (F.s_ne z))
    (Q_ne (F.avoid z))


/-- Five finite poles of the pencil. The indexing is arbitrary until
the simultaneous marking is chosen. -/
def poles : Fin 5 ≃ {x : ℂ | D.eval x = 0} := by
  have : Finite {x : ℂ | D.eval x = 0} :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_D]; decide)
  exact (Finite.equivFinOfCardEq card_zero_D).symm

theorem pole_ne (i : Fin 5) : (poles i).val ≠ 0 := by
  intro h
  have hp : D.eval (poles i).val = 0 := (poles i).property
  rw [h] at hp
  norm_num [D] at hp

/-- Send the wide pole to zero and the five other poles to their reciprocals. -/
def omitted : Fin 6 → ℂ := Fin.cons 0 (fun i => (poles i).val⁻¹)

theorem distinct : Function.Injective omitted := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨i,hi⟩
    exact inv_ne_zero (pole_ne i) hi
  · intro i j h
    exact poles.injective (Subtype.ext (inv_injective h))

theorem marked (F : Sheet) : Marked F.coord⁻¹ omitted := by
  intro z hz
  have ha := F.analytic_coord z hz
  have hd := F.deriv_ne hz
  by_cases h : F.coord z = 0
  · right
    refine ⟨ha.meromorphicAt.inv,?_⟩
    rw [meromorphicOrderAt_inv,ha.meromorphicOrderAt_eq,
      ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h hd]
    rfl
  left
  refine ⟨ha.inv h,?_,?_⟩
  · rw [deriv_inv'' ha.differentiableAt h]
    simp [hd,h]
  · intro i
    cases i using Fin.cases with
    | zero => exact inv_ne_zero h
    | succ i =>
      intro he
      have he' : F.coord z = (poles i).val := inv_injective he
      exact F.avoid (ofComplex z) (by change D.eval (F.coord z) = 0; rw [he']; exact (poles i).2)

/-- No hypothesis on a coordinate or its derivative remains in this step. -/
theorem primitives (F : Sheet) :
    ∃ f X Y H, AnalyticOnNhd ℂ f U ∧ (∀ z ∈ U, f z ≠ 0) ∧
      (∀ z ∈ U, (fun w => f w ^ 2) =ᶠ[𝓝[≠] z] cubic F.coord⁻¹ omitted) ∧
      PrimitiveData f X Y H :=
  F.marked.exists_primitives

theorem exists_marked_primitives :
    ∃ (T : ℂ → ℂ) (a : Fin 6 → ℂ) (f X Y H : ℂ → ℂ),
      Function.Injective a ∧ Marked T a ∧ AnalyticOnNhd ℂ f U ∧
      (∀ z ∈ U, f z ≠ 0) ∧ (∀ z ∈ U, (fun w => f w ^ 2) =ᶠ[𝓝[≠] z] cubic T a) ∧
      PrimitiveData f X Y H := by
  obtain ⟨F⟩ := (inferInstance : Nonempty Sheet)
  obtain ⟨f,X,Y,H,hf,hn,he,hp⟩ := F.primitives
  exact ⟨F.coord⁻¹,omitted,f,X,Y,H,distinct,F.marked,hf,hn,he,hp⟩

end Sheet
end S3xS3.Analysis

#print axioms S3xS3.Analysis.Sheet.card
#print axioms S3xS3.Analysis.Sheet.atRegular
#print axioms S3xS3.Analysis.Sheet.derivative
#print axioms S3xS3.Analysis.Sheet.exists_marked_primitives
