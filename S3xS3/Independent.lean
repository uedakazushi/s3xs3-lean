/-
The chart formula also follows statements/mo-438252.lean by
@samuelmichelich (Codex, gpt-6.2-sol), Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under Apache 2.0, see third_party/Apache-2.0.txt.
https://github.com/lefttosolve2/open-math-agents/blob/b3ed6a6c34e79948845d7f88a96a6ab699121aec/statements/mo-438252.lean
Changes: fix the standard smooth product, use ordinary inverse charts and
analyticity in a neighborhood of every point of each chart image.
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-! Independent statement using only mathlib. The product atlas on the
real side of each identity map is the standard product of sphere atlases.
Neither the fixed statement nor the construction is imported here. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff
open Manifold

namespace IndependentVolumeCheck

abbrev S := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
abbrev X := S × S
abbrev V := EuclideanSpace ℂ (Fin 3)

def assertion : Prop :=
  ∃ (_ : ChartedSpace V X) (_ : IsManifold 𝓘(ℂ,V) ω X),
    ContMDiff 𝓘(ℝ,V) ((𝓡 3).prod (𝓡 3)) ∞ (@id X) ∧
    ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,V) ∞ (@id X) ∧
    ∃ η : (x : X) → ContinuousAlternatingMap ℂ (TangentSpace 𝓘(ℂ,V) x) ℂ (Fin 3),
      (∀ x, η x ≠ 0) ∧
      ∀ p : X, AnalyticOnNhd ℂ
        (fun z : V ↦ η ((chartAt V p).symm z)
          (fun i : Fin 3 ↦ mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) (chartAt V p).symm z
            (EuclideanSpace.single i (1 : ℂ))))
        (chartAt V p).target

end IndependentVolumeCheck
