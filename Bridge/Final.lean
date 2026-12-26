module

public import SurgeryModel
public import InverseSurgery
import SphereSixComplex.Prerequisites.Topology.Sphere.Recognition

/-!
# A holomorphic volume form on the standard smooth product

The primitive framed surgery produces a smooth simply connected integral
homology six-sphere. Recognition uses its actual smooth atlas. Inverse surgery
then gives the product diffeomorphism needed to transport the analytic data.
-/

@[expose] public section
noncomputable section

namespace S3xS3.Analysis.Six
open Surgery NoExoticSixSphere.GLOrthonormalization
open scoped ContDiff Manifold

/-- The real manifold underlying the volume model is the standard smooth product. -/
theorem product_diffeomorph (S : Six) :
    Nonempty (S.Model ≃ₘ⟮S3xS3.R, S3xS3.P⟯ SphereProduct) := by
  let _ := S.model_hausdorff
  let _ := S.realManifold
  let _ := linearRechart (M := S.Model) realCoordinates
  let _ := isManifold_linearRechart (M := S.Model) (n := ∞) realCoordinates
  obtain ⟨A, ⟨d⟩, hs, hH⟩ := S.surgery
  let _ := d.charted
  let _ := d.smooth
  let _ : SimplyConnectedSpace (Result A) := hs
  let _ := ChartedSpace.secondCountable_of_sigmaCompact (Vector 6) (Result A)
  have h := SphereSixComplex.SmoothSixSphere.nonempty_diffeomorph hH
  obtain ⟨e⟩ := inverse_surgery d h
  exact ⟨S.product_of_real e⟩

end S3xS3.Analysis.Six

/-- There is a complex analytic atlas compatible with the standard smooth
product structure and carrying a nowhere vanishing holomorphic three-form. -/
theorem S3xS3.exists_k_trivial : S3xS3.Target := by
  obtain ⟨S⟩ := S3xS3.Analysis.Six.exists_six
  obtain ⟨e⟩ := S.product_diffeomorph
  exact S.target e

#print axioms S3xS3.Analysis.Six.product_diffeomorph
#print axioms S3xS3.exists_k_trivial
