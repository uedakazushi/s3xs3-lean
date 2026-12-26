module
public import PrimitiveFace
public import SurgeryDual
public import MiddleSphere
public import Wikipedia.SmoothSixDPoincare.FramedSurgerySmoothBoundary

/-! Perform a single smooth surgery on the volume model and compute the outgoing boundary. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology
open Wikipedia.HopfProblem Wikipedia.HopfProblem.SingularMayerVietoris
open CategoryTheory AlgebraicTopology SphereSixComplex

namespace Surgery
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Vector 6) M]
  [IsManifold (𝓡 6) ∞ M] [T2Space M] [CompactSpace M]

abbrev Data (A : Face M) := FramedSurgery.SmoothBoundaryData (E := Vector 4) A 2

omit [IsManifold (𝓡 6) ∞ M] in
theorem homology [SimplyConnectedSpace M] [Subsingleton (IntegralSingularHomology 2 M)]
    [Subsingleton (IntegralSingularHomology 4 M)] {A : Face M}
    (hp : Primitive (pair A).attachingSphere) (d : Data A) (k : ℕ) :
    Nonempty (IntegralSingularHomology k (Result A) ≃+
      IntegralSingularHomology k SphereSixComplex.SixSphere) := by
  let _ := d.charted
  let _ := d.smooth
  let _ := simply (pair A)
  exact newHomology (pair A) hp k

def realCoordinates : S3xS3.ComplexModel ≃L[ℝ] Vector 6 :=
  SphereSixComplex.complexToRealModel

end Surgery

namespace Six
open Surgery
variable (S : Six)

theorem surgery :
    let _ := S.model_hausdorff
    let _ := S.realManifold
    let _ := linearRechart (M := S.Model) realCoordinates
    let _ := isManifold_linearRechart (M := S.Model) (n := ∞) realCoordinates
    ∃ A : Face S.Model, Nonempty (Data A) ∧ SimplyConnectedSpace (Result A) ∧
      ∀ k, Nonempty (IntegralSingularHomology k (Result A) ≃+
        IntegralSingularHomology k SphereSixComplex.SixSphere) := by
  let _ := S.model_hausdorff
  let _ := S.realManifold
  let _ := linearRechart (M := S.Model) realCoordinates
  let _ := isManifold_linearRechart (M := S.Model) (n := ∞) realCoordinates
  let _ := S.simply
  let _ := S.hTwo
  let _ := S.hFour_vanish
  obtain ⟨f,hf⟩ := S.primitive_sphere
  have hp : Primitive f := ⟨S.pairCoordinates,SmoothCube.integralCubeSphereClass,hf⟩
  obtain ⟨A,hA⟩ := primitive_face hp
  obtain ⟨d⟩ := FramedSurgery.nonempty_smoothBoundaryData (E := Vector 4) A 2
  exact ⟨A,⟨d⟩,Surgery.simply (pair A),Surgery.homology hA d⟩

def product_of_real :
    let _ := S.realManifold
    let _ := linearRechart (M := S.Model) realCoordinates
    (S.Model ≃ₘ⟮𝓡 6, S3xS3.P⟯ SphereProduct) →
      (S.Model ≃ₘ⟮S3xS3.R, S3xS3.P⟯ SphereProduct) := by
  let _ := S.realManifold
  let _ := linearRechart (M := S.Model) realCoordinates
  dsimp only
  intro d
  exact (linearRechartDiffeomorph (M := S.Model) (n := ∞) realCoordinates).trans d

theorem target_of_real_product :
    let _ := S.realManifold
    let _ := linearRechart (M := S.Model) realCoordinates
    (S.Model ≃ₘ⟮𝓡 6, S3xS3.P⟯ SphereProduct) → Target :=
  fun d ↦ S.target (S.product_of_real d)

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.homology
#print axioms S3xS3.Analysis.Six.surgery
#print axioms S3xS3.Analysis.Six.product_of_real
#print axioms S3xS3.Analysis.Six.target_of_real_product
