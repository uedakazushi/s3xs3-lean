module

public import S3xS3.Statement
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Instances.Matrix

/-!
# Gluing a holomorphic volume form by a Jacobian cocycle

This turns scalar functions on preferred complex charts into a section of
the alternating cotangent bundle in the sense of `S3xS3.Statement`.
-/

@[expose] public section

open Manifold
open scoped Manifold ContDiff

namespace S3xS3

noncomputable section

abbrev volumeBasis : Module.Basis (Fin 3) ℂ ComplexModel :=
  (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis

/-- The coordinate form dz₁ ∧ dz₂ ∧ dz₃. -/
def coordinateVolume : ContinuousAlternatingMap ℂ ComplexModel ℂ (Fin 3) where
  toAlternatingMap := volumeBasis.det
  cont := by
    change Continuous (fun v : Fin 3 → ComplexModel => (volumeBasis.toMatrix v).det)
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (volumeBasis.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

theorem standardFrame_eq_basis :
    (fun j => EuclideanSpace.single (𝕜 := ℂ) (ι := Fin 3) j 1) = ⇑volumeBasis := by
  funext j
  exact (EuclideanSpace.basisFun_apply (Fin 3) ℂ j).symm

theorem coordinateVolume_on_columns (F : ComplexModel →L[ℂ] ComplexModel) :
    coordinateVolume (fun j => F (EuclideanSpace.single j 1)) =
      LinearMap.det F.toLinearMap := by
  change volumeBasis.det (F.toLinearMap ∘ (fun j => EuclideanSpace.single j 1)) = _
  rw [standardFrame_eq_basis, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ComplexModel X]

/-- The tangent space at x is represented in the preferred chart at x. -/
def formOfCoefficients (a : X → ComplexModel → ℂ) : TopForm X :=
  fun x => a x (extChartAt I x x) • coordinateVolume

theorem formOfCoefficients_ne_zero (a : X → ComplexModel → ℂ)
    (ha : ∀ p, ∀ z ∈ (extChartAt I p).target, a p z ≠ 0) (x : X) :
    formOfCoefficients a x ≠ 0 := by
  intro hx
  apply ha x _ (mem_extChartAt_target x)
  have he := congrArg (fun f : ContinuousAlternatingMap ℂ ComplexModel ℂ (Fin 3) =>
    f volumeBasis) hx
  change a x (extChartAt I x x) * volumeBasis.det volumeBasis = 0 at he
  rwa [Module.Basis.det_self, mul_one] at he

variable [IsManifold I ω X]

/-- Chain rule for the transition from p to q on the overlap. -/
theorem transitionDerivative (p q : X) (z : ComplexModel)
    (hz : z ∈ (extChartAt I p).target)
    (hx : (extChartAt I p).symm z ∈ (extChartAt I q).source) :
    fderiv ℂ ((extChartAt I q) ∘ (extChartAt I p).symm) z =
      (mfderiv I I (extChartAt I q) ((extChartAt I p).symm z) :
        ComplexModel →L[ℂ] ComplexModel).comp
          (mfderiv I I (extChartAt I p).symm z : ComplexModel →L[ℂ] ComplexModel) := by
  have h := mdifferentiableWithinAt_extChartAt_symm hz
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  rw [extChartAt_source] at hx
  have hc := mfderiv_comp z (mdifferentiableAt_extChartAt (I := I) hx) h
  rw [mfderiv_eq_fderiv] at hc
  exact hc

/-- The preferred chart at the image identifies the tangent space with the
model vector space, so the derivative of the transition is the tangent map
of the original inverse chart. -/
theorem preferredDerivative (p : X) (z : ComplexModel) (hz : z ∈ (extChartAt I p).target) :
    fderiv ℂ ((extChartAt I ((extChartAt I p).symm z)) ∘ (extChartAt I p).symm) z =
      (mfderiv I I (extChartAt I p).symm z : ComplexModel →L[ℂ] ComplexModel) := by
  rw [transitionDerivative p _ z hz (mem_extChartAt_source _), mfderiv_extChartAt_self]
  rfl

/-- On a chart overlap the coefficient transforms by the complex Jacobian
of the transition from p to q. The identity is required only on the overlap. -/
def JacobianCocycle (a : X → ComplexModel → ℂ) : Prop :=
  ∀ p q : X, ∀ z ∈ (extChartAt I p).target,
    (extChartAt I p).symm z ∈ (extChartAt I q).source →
      a p z = a q (extChartAt I q ((extChartAt I p).symm z)) *
        LinearMap.det (fderiv ℂ ((extChartAt I q) ∘ (extChartAt I p).symm) z).toLinearMap

/-- The global alternating form recovers the prescribed coefficient on each chart. -/
theorem JacobianCocycle.chartCoefficient_eq {a : X → ComplexModel → ℂ}
    (ha : JacobianCocycle a) (p : X) (z : ComplexModel) (hz : z ∈ (extChartAt I p).target) :
    chartCoefficient (formOfCoefficients a) p z = a p z := by
  have h := ha p _ z hz (mem_extChartAt_source _)
  rw [preferredDerivative p z hz] at h
  let x := (extChartAt I p).symm z
  let D : ComplexModel →L[ℂ] ComplexModel := mfderiv I I (extChartAt I p).symm z
  change a x (extChartAt I x x) * coordinateVolume (fun j => D (EuclideanSpace.single j 1)) = _
  rw [coordinateVolume_on_columns D]
  exact h.symm

/-- Scalar data on the complex charts suffice to trivialize the canonical bundle. -/
theorem hasTrivialCanonicalBundle_of_jacobianCocycle (a : X → ComplexModel → ℂ)
    (hhol : ∀ p, ContDiffOn ℂ ω (a p) (extChartAt I p).target)
    (hne : ∀ p, ∀ z ∈ (extChartAt I p).target, a p z ≠ 0)
    (hglue : JacobianCocycle a) :
    HasTrivialCanonicalBundle X := by
  refine ⟨formOfCoefficients a, formOfCoefficients_ne_zero a hne, fun p => ?_⟩
  exact (hhol p).congr (hglue.chartCoefficient_eq p)

/-- A three-form is determined by its value on the standard frame. -/
theorem topForm_eq_scalar (α : ContinuousAlternatingMap ℂ ComplexModel ℂ (Fin 3)) :
    α = α (fun j => EuclideanSpace.single j 1) • coordinateVolume := by
  rw [standardFrame_eq_basis]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact α.toAlternatingMap.eq_smul_basis_det volumeBasis

/-- At any point in the chart the section is the coefficient times the
pullback of the coordinate volume. No regularity of the section is needed. -/
theorem topForm_in_chart (η : TopForm X) (p x : X) (hx : x ∈ (extChartAt I p).source)
    (v : Fin 3 → ComplexModel) :
    η x v = chartCoefficient η p (extChartAt I p x) *
      coordinateVolume (fun j => mfderiv I I (extChartAt I p) x (v j)) := by
  let D : ComplexModel →L[ℂ] ComplexModel :=
    mfderiv I I (extChartAt I p).symm (extChartAt I p x)
  let E : ComplexModel →L[ℂ] ComplexModel := mfderiv I I (extChartAt I p) x
  have hDE : D.comp E = ContinuousLinearMap.id ℂ _ := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  have H := topForm_eq_scalar
    ((η ((extChartAt I p).symm (extChartAt I p x)) :
        ContinuousAlternatingMap ℂ ComplexModel ℂ (Fin 3)).compContinuousLinearMap D)
  have he := congrArg (fun α : ContinuousAlternatingMap ℂ ComplexModel ℂ (Fin 3) =>
    α (E ∘ v)) H
  change η ((extChartAt I p).symm (extChartAt I p x)) ((D.comp E) ∘ v) =
    chartCoefficient η p (extChartAt I p x) * coordinateVolume (E ∘ v) at he
  rw [hDE, (extChartAt I p).left_inv hx] at he
  exact he

theorem chartCoefficient_ne_zero {η : TopForm X} (hne : ∀ x, η x ≠ 0)
    (p : X) (z : ComplexModel) (hz : z ∈ (extChartAt I p).target) :
    chartCoefficient η p z ≠ 0 := by
  intro h
  apply hne ((extChartAt I p).symm z)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := topForm_in_chart η p _ ((extChartAt I p).map_target hz) v
  rw [(extChartAt I p).right_inv hz, h, zero_mul] at hv
  exact hv

/-- The Jacobian transformation law holds for every pointwise section. -/
theorem chartCoefficient_cocycle (η : TopForm X) : JacobianCocycle (chartCoefficient η) := by
  intro p q z hz hx
  let x := (extChartAt I p).symm z
  let D : ComplexModel →L[ℂ] ComplexModel := mfderiv I I (extChartAt I p).symm z
  rw [← coordinateVolume_on_columns, transitionDerivative p q z hz hx]
  exact topForm_in_chart η q x hx (fun j => D (EuclideanSpace.single j 1))

/-- Recovering the global form after extracting its local coefficients. -/
theorem formOfCoefficients_chartCoefficient (η : TopForm X) :
    formOfCoefficients (chartCoefficient η) = η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have h := topForm_in_chart η x x (mem_extChartAt_source x) v
  rw [mfderiv_extChartAt_self] at h
  exact h.symm

/-- The scalar Jacobian problem is equivalent to the tangent-space problem. -/
theorem hasTrivialCanonicalBundle_iff_jacobianCocycle :
    HasTrivialCanonicalBundle X ↔
      ∃ a : X → ComplexModel → ℂ,
        (∀ p, ContDiffOn ℂ ω (a p) (extChartAt I p).target) ∧
        (∀ p, ∀ z ∈ (extChartAt I p).target, a p z ≠ 0) ∧
        JacobianCocycle a := by
  constructor
  · rintro ⟨η, hne, hhol⟩
    exact ⟨chartCoefficient η, hhol, chartCoefficient_ne_zero hne, chartCoefficient_cocycle η⟩
  · rintro ⟨a, hhol, hne, hglue⟩
    exact hasTrivialCanonicalBundle_of_jacobianCocycle a hhol hne hglue

end

end S3xS3
