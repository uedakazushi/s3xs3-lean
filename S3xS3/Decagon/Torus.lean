module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Period matrices of the torus fibration -/

@[expose] public section
namespace S3xS3.Decagon.Period
section Lattice

variable {K : Type*} [Field K]

/-- Periods in the order used by the integral monodromy matrices. -/
def period (t τ σ x y m n : K) : K × K :=
  (m + n*τ, x - t*y + n*σ)

/-- The shear on the complex torus coordinates, with automorphy factor `j`. -/
def shear (j f : K) (z : K × K) : K × K := (z.1,z.2 / j + f*z.1)

theorem projection {a b c d t t' : K} (hdet : a*d-b*c = 1) (hj : c*t+d ≠ 0)
    (ht : t' = (a*t+b)/(c*t+d)) (x y : K) :
    (a*x+b*y)-t'*(c*x+d*y) = (x-t*y)/(c*t+d) := by
  apply (eq_div_iff hj).mpr
  have h := (eq_div_iff hj).mp ht
  linear_combination (x-t*y)*hdet - (c*x+d*y)*h

/-- The action on every period vector has upper blocks `M`, `[C₁ C₂]`,
where `C₁=(p,q)` and `C₂=(r,s)`. The lower blocks are zero and the identity.
The two equations on `X',Y'` express continuation of the first primitive. -/
theorem period_transport {a b c d t t' A B X Y X' Y' p q r s : K}
    (hdet : a*d-b*c = 1) (hj : c*t+d ≠ 0) (ht : t' = (a*t+b)/(c*t+d))
    (hb : B ≠ 0) (hx : X' = a*X+b*Y+A*p+B*r) (hy : Y' = c*X+d*Y+A*q+B*s)
    (x y m n : K) :
    shear (c*t+d) (p-t'*q) (period t (-A/B) (-(X-t*Y)/B) x y m n) =
      period t' (-A/B) (-(X'-t'*Y')/B)
        (a*x+b*y+p*m+r*n) (c*x+d*y+q*m+s*n) m n := by
  simp only [period, shear, hx, hy, Prod.mk.injEq, true_and]
  have h1 := projection hdet hj ht x y
  have h2 := projection hdet hj ht X Y
  field_simp at h1 h2 ⊢
  linear_combination -B*h1 + n*h2

end Lattice

noncomputable section

/-- Real-linear period matrix, acting on columns ordered as (x,y,m,n). -/
def periodMap (t τ σ : ℂ) : (Fin 4 → ℝ) →ₗ[ℝ] ℂ × ℂ where
  toFun u := period t τ σ (u 0) (u 1) (u 2) (u 3)
  map_add' u v := by
    simp only [period, Pi.add_apply, Complex.ofReal_add, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  map_smul' a u := by
    simp only [period, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Prod.smul_mk, Complex.real_smul, Prod.mk.injEq]
    constructor <;> ring

theorem periodMap_injective {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ) :
    Function.Injective (periodMap t τ σ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change period t τ σ (u 0) (u 1) (u 2) (u 3) = ((0,0) : ℂ × ℂ) at hu
  simp only [period, Prod.mk.injEq] at hu
  have h3 : u 3 = 0 := by
    have h := congrArg Complex.im hu.1
    simp [hτ] at h
    exact h
  have h2 : u 2 = 0 := by simpa [h3] using hu.1
  have h1 : u 1 = 0 := by
    have h := congrArg Complex.im hu.2
    simp [h3, ht] at h
    exact h
  have h0 : u 0 = 0 := by simpa [h1,h3] using hu.2
  funext i
  fin_cases i <;> simp [h0,h1,h2,h3]

/-- In particular the periods form a real basis for every value of the extension
parameter σ. No polarization condition is needed. -/
def periodEquiv {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ) :
    (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ :=
  (LinearMap.linearEquivOfInjective (periodMap t τ σ) (periodMap_injective ht hτ σ)
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])).toContinuousLinearEquiv

@[simp] theorem periodEquiv_apply {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ)
    (u : Fin 4 → ℝ) :
    periodEquiv ht hτ σ u = period t τ σ (u 0) (u 1) (u 2) (u 3) := rfl

/-- Integral span of the four marked periods. -/
def periodHom (t τ σ : ℂ) : (Fin 4 → ℤ) →+ ℂ × ℂ where
  toFun u := period t τ σ (u 0) (u 1) (u 2) (u 3)
  map_zero' := by simp [period]
  map_add' u v := by
    simp only [period, Pi.add_apply, Int.cast_add, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring

theorem integer_period {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ)
    (u : Fin 4 → ℤ) :
    periodEquiv ht hτ σ (fun i => (u i : ℝ)) = periodHom t τ σ u := by
  rw [periodEquiv_apply]
  simp only [Complex.ofReal_intCast]
  rfl

def lattice (t τ σ : ℂ) : AddSubgroup (ℂ × ℂ) := (periodHom t τ σ).range

theorem mem_lattice {t τ σ : ℂ} {v : ℂ × ℂ} :
    v ∈ lattice t τ σ ↔ ∃ x y m n : ℤ, period t τ σ x y m n = v := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u 0,u 1,u 2,u 3,rfl⟩
  · rintro ⟨x,y,m,n,rfl⟩
    exact ⟨![x,y,m,n],rfl⟩

/-- Genuine equality of integral lattices. For the reverse inclusion we invert the
two-by-two determinant-one block over ℤ, keeping the lower coordinates fixed. -/
theorem shear_lattice {a b c d p q r s : ℤ} {t t' A B X Y X' Y' : ℂ}
    (hdet : a*d-b*c = 1) (hj : c*t+d ≠ 0) (ht : t' = (a*t+b)/(c*t+d))
    (hb : B ≠ 0) (hx : X' = a*X+b*Y+A*p+B*r) (hy : Y' = c*X+d*Y+A*q+B*s) :
    shear (c*t+d) (p-t'*q) '' (lattice t (-A/B) (-(X-t*Y)/B) : Set (ℂ × ℂ)) =
      (lattice t' (-A/B) (-(X'-t'*Y')/B) : Set (ℂ × ℂ)) := by
  have h (x y m n : ℤ) :
      shear (c*t+d) (p-t'*q) (period t (-A/B) (-(X-t*Y)/B) x y m n) =
        period t' (-A/B) (-(X'-t'*Y')/B)
          ((a*x+b*y+p*m+r*n : ℤ) : ℂ) ((c*x+d*y+q*m+s*n : ℤ) : ℂ) m n := by
    push_cast
    exact period_transport (by exact_mod_cast hdet) hj ht hb hx hy _ _ _ _
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,y,m,n,rfl⟩ := mem_lattice.mp hv
    exact mem_lattice.mpr ⟨_,_,m,n,(h x y m n).symm⟩
  · intro v hv
    obtain ⟨x,y,m,n,rfl⟩ := mem_lattice.mp hv
    let i := d*(x-p*m-r*n) - b*(y-q*m-s*n)
    let j := a*(y-q*m-s*n) - c*(x-p*m-r*n)
    have hi : a*i+b*j+p*m+r*n = x := by
      unfold i j
      linear_combination (x-p*m-r*n)*hdet
    have hj' : c*i+d*j+q*m+s*n = y := by
      unfold i j
      linear_combination (y-q*m-s*n)*hdet
    exact ⟨_,mem_lattice.mpr ⟨i,j,m,n,rfl⟩,by rw [h,hi,hj']⟩

/-- The fibre map on the covering vector spaces. -/
def shearEquiv {j : ℂ} (hj : j ≠ 0) (f : ℂ) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := shear j f
      invFun := fun z => (z.1,(z.2-f*z.1)*j)
      left_inv := by
        rintro ⟨x,y⟩
        simp [shear, hj]
      right_inv := by
        rintro ⟨x,y⟩
        simp [shear, hj]
      map_add' := by
        intro x y
        simp only [shear, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq,
          true_and]
        ring
      map_smul' := by
        intro a x
        simp only [shear, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk,
          smul_eq_mul, Prod.mk.injEq, true_and]
        ring }

/-- A continuous linear equivalence taking one period lattice onto the other
induces a homeomorphism of additive quotients. -/
def descend {K E F : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace K E] [NormedSpace K F]
    (e : E ≃L[K] F) (L : AddSubgroup E) (L' : AddSubgroup F)
    (h : e '' (L : Set E) = (L' : Set F)) : (E ⧸ L) ≃ₜ (F ⧸ L') where
  toEquiv := (QuotientAddGroup.congr L L' e.toLinearEquiv.toAddEquiv
    (SetLike.coe_injective h)).toEquiv
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk L).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp e.continuous
  continuous_invFun := by
    apply (QuotientAddGroup.isQuotientMap_mk L').continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp e.symm.continuous

/-- Descent of the shear to the period tori for a single change of chart.
This statement concerns fixed fibres. -/
def torusTransition {a b c d p q r s : ℤ} {t t' A B X Y X' Y' : ℂ}
    (hdet : a*d-b*c = 1) (hj : c*t+d ≠ 0) (ht : t' = (a*t+b)/(c*t+d))
    (hb : B ≠ 0) (hx : X' = a*X+b*Y+A*p+B*r) (hy : Y' = c*X+d*Y+A*q+B*s) :
    ((ℂ × ℂ) ⧸ lattice t (-A/B) (-(X-t*Y)/B)) ≃ₜ
      ((ℂ × ℂ) ⧸ lattice t' (-A/B) (-(X'-t'*Y')/B)) :=
  descend (shearEquiv hj (p-t'*q)) _ _ (shear_lattice hdet hj ht hb hx hy)

/-- Coordinatewise quotient of the real coefficient space. -/
def modOne : (Fin 4 → ℝ) →+ UnitAddTorus (Fin 4) where
  toFun u i := (u i : AddCircle (1:ℝ))
  map_zero' := by funext i; exact QuotientAddGroup.mk_zero _
  map_add' u v := by funext i; exact AddCircle.coe_add _ _ _

theorem modOne_quotient : IsOpenQuotientMap modOne := by
  exact IsOpenQuotientMap.piMap
    (f := fun _ : Fin 4 => (QuotientAddGroup.mk : ℝ → AddCircle (1:ℝ)))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

theorem mem_modOne_ker {u : Fin 4 → ℝ} :
    u ∈ modOne.ker ↔ ∃ n : Fin 4 → ℤ, (fun i => (n i : ℝ)) = u := by
  simp only [AddMonoidHom.mem_ker, funext_iff, modOne, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  exact Classical.skolem

/-- The standard additive quotient is the product of four circles. -/
def standardTorus : ((Fin 4 → ℝ) ⧸ modOne.ker) ≃ₜ UnitAddTorus (Fin 4) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective modOne modOne_quotient.surjective
  refine ⟨e.toEquiv, ?_, ?_⟩
  · apply (QuotientAddGroup.isQuotientMap_mk modOne.ker).continuous_iff.mpr
    exact modOne_quotient.continuous
  · apply modOne_quotient.isQuotientMap.continuous_iff.mpr
    have h : e.symm ∘ modOne = (QuotientAddGroup.mk : _ → _ ⧸ modOne.ker) := by
      funext u
      exact e.symm_apply_apply (QuotientAddGroup.mk u)
    change Continuous (e.symm ∘ modOne)
    rw [h]
    exact QuotientAddGroup.continuous_mk

/-- A marked homeomorphism from the product of four circles onto a smooth fibre. -/
def fibreHomeomorph {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ) :
    UnitAddTorus (Fin 4) ≃ₜ ((ℂ × ℂ) ⧸ lattice t τ σ) := by
  refine standardTorus.symm.trans (descend (periodEquiv ht hτ σ) modOne.ker _ ?_)
  apply Set.Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨n,rfl⟩ := mem_modOne_ker.mp hu
    exact ⟨n,(integer_period ht hτ σ n).symm⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨_,mem_modOne_ker.mpr ⟨n,rfl⟩,integer_period ht hτ σ n⟩

theorem fibreHomeomorph_apply {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ)
    (u : Fin 4 → ℝ) :
    fibreHomeomorph ht hτ σ (modOne u) = QuotientAddGroup.mk (periodMap t τ σ u) := by
  have h : standardTorus.symm (modOne u) = QuotientAddGroup.mk u :=
    standardTorus.symm_apply_apply (QuotientAddGroup.mk u)
  unfold fibreHomeomorph
  rw [Homeomorph.trans_apply, h]
  rfl

/-- In the fixed four-circle model the change of chart acts by precisely the
integral block matrix, on all real lifts. -/
theorem transition_marking {a b c d p q r s : ℤ} {t t' A B X Y X' Y' : ℂ}
    (hdet : a*d-b*c = 1) (hj : c*t+d ≠ 0) (ht : t' = (a*t+b)/(c*t+d))
    (hb : B ≠ 0) (hx : X' = a*X+b*Y+A*p+B*r) (hy : Y' = c*X+d*Y+A*q+B*s)
    (h₁ : t.im ≠ 0) (h₂ : t'.im ≠ 0) (hτ : (-A/B).im ≠ 0) (x y m n : ℝ) :
    torusTransition hdet hj ht hb hx hy
      (fibreHomeomorph h₁ hτ (-(X-t*Y)/B) (modOne ![x,y,m,n])) =
    fibreHomeomorph h₂ hτ (-(X'-t'*Y')/B)
      (modOne ![a*x+b*y+p*m+r*n,c*x+d*y+q*m+s*n,m,n]) := by
  rw [fibreHomeomorph_apply, fibreHomeomorph_apply]
  change QuotientAddGroup.mk
    (shear (c*t+d) (p-t'*q) (period t (-A/B) (-(X-t*Y)/B) x y m n)) =
      (QuotientAddGroup.mk (period t' (-A/B) (-(X'-t'*Y')/B)
       ((a*x+b*y+p*m+r*n : ℝ) : ℂ) ((c*x+d*y+q*m+s*n : ℝ) : ℂ) m n) :
       (ℂ × ℂ) ⧸ lattice t' (-A/B) (-(X'-t'*Y')/B))
  congr 1
  push_cast
  exact period_transport (by exact_mod_cast hdet) hj ht hb hx hy _ _ _ _

theorem compact_torus {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ) :
    CompactSpace ((ℂ × ℂ) ⧸ lattice t τ σ) := (fibreHomeomorph ht hτ σ).compactSpace

theorem hausdorff_torus {t τ : ℂ} (ht : t.im ≠ 0) (hτ : τ.im ≠ 0) (σ : ℂ) :
    T2Space ((ℂ × ℂ) ⧸ lattice t τ σ) := (fibreHomeomorph ht hτ σ).t2Space

end
end S3xS3.Decagon.Period
