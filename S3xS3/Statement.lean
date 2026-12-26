/-
The top-form definitions below adapt statements/mo-438252.lean by
@samuelmichelich (Codex, gpt-6.2-sol), Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under Apache 2.0, see third_party/Apache-2.0.txt.
https://github.com/lefttosolve2/open-math-agents/blob/b3ed6a6c34e79948845d7f88a96a6ab699121aec/statements/mo-438252.lean
Changes: new namespace, named chart coefficient and holomorphicity predicate,
and a fixed smooth product in place of the minimal Betti number conditions.

The identity-diffeomorphism criterion follows SphereSixComplex.ChallengeDefs:
https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/ChallengeDefs.lean
Here we use the two different real models directly.
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# A holomorphic volume form on the standard smooth product of two three-spheres

`Target` is the proposition to prove. Its only dependency is mathlib.
The product topology, the two unit spheres and their real atlas are fixed.
-/

@[expose] public section

open Manifold
open scoped ContDiff Manifold

namespace S3xS3

noncomputable section

abbrev ThreeSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
abbrev SphereProduct := ThreeSphere × ThreeSphere
abbrev ComplexModel := EuclideanSpace ℂ (Fin 3)

abbrev I := modelWithCornersSelf ℂ ComplexModel
abbrev R := modelWithCornersSelf ℝ ComplexModel
abbrev P := (𝓡 3).prod (𝓡 3)

/-- A pointwise complex alternating three-form, with no regularity imposed yet. -/
abbrev TopForm (X : Type*) [TopologicalSpace X] [ChartedSpace ComplexModel X] :=
  (x : X) → ContinuousAlternatingMap ℂ (TangentSpace I x) ℂ (Fin 3)

section Forms

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ComplexModel X]

/-- Evaluate the pullback by the inverse chart on the ordered standard basis.
Only values in the chart target are used. -/
def chartCoefficient (η : TopForm X) (p : X) (z : ComplexModel) : ℂ :=
  let c := extChartAt I p
  let D := mfderiv I I c.symm z
  η (c.symm z) (fun j => D (EuclideanSpace.single j 1))

/-- Analyticity in every preferred chart for the given complex atlas. -/
def IsHolomorphicTopForm (η : TopForm X) : Prop :=
  ∀ p : X, ContDiffOn ℂ ω (chartCoefficient η p) (extChartAt I p).target

end Forms

/-- A nowhere vanishing holomorphic section of the canonical line bundle. -/
def HasTrivialCanonicalBundle (X : Type*) [TopologicalSpace X] [ChartedSpace ComplexModel X]
    [IsManifold I ω X] : Prop :=
  ∃ η : TopForm X, (∀ x, η x ≠ 0) ∧ IsHolomorphicTopForm η

/-- The identity must be smooth both ways. Its source uses the complex charts
viewed over ℝ and its target uses the product of the two standard sphere atlases. -/
def SmoothlyCompatible [ChartedSpace ComplexModel SphereProduct] : Prop :=
  ∃ d : SphereProduct ≃ₘ⟮R, P⟯ SphereProduct, ∀ x, d x = x

/-- Existence part of Theorem 1.1 of the volume-sphere manuscript. -/
def Target : Prop :=
  ∃ (_ : ChartedSpace ComplexModel SphereProduct) (_ : IsManifold I ω SphereProduct),
    SmoothlyCompatible ∧ HasTrivialCanonicalBundle SphereProduct

end

end S3xS3
