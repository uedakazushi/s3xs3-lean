module
public import HandlePair
public import FramedTube
public import Wikipedia.HopfProblem.DegreeCollapseEmbeddedSphereRepresentative
public import Wikipedia.SmoothSixDPoincare.FramedSurgeryBoundaryPair
public import Wikipedia.HopfProblem.PeriodTorusHigherHomologyCircleHomotopy

/-! Represent a primitive class by the attaching sphere of an actual smooth surgery. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology
open Wikipedia.HopfProblem Wikipedia.HopfProblem.SingularMayerVietoris
open Wikipedia.HopfProblem.SphereHomology
open Wikipedia.HopfProblem.DegreeCollapse.SurgeryPairBody

namespace Surgery
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Vector 6) M]
  [IsManifold (𝓡 6) ∞ M] [T2Space M]

open FramedSurgery
variable [CompactSpace M]

abbrev Result (A : Face M) := Boundary (E := Vector 4) A 2

abbrev pair (A : Face M) := boundaryPair (E := Vector 4) A 2

omit [IsManifold (𝓡 6) ∞ M] in
theorem attaching_core (A : Face M) : (pair A).attachingSphere = core A :=
  ContinuousMap.ext fun _ ↦ rfl

theorem primitive_face [SimplyConnectedSpace M] {f : C(Sphere 3,M)} (hp : Primitive f) :
    ∃ A : Face M, Primitive (pair A).attachingSphere := by
  obtain ⟨e⟩ := embedding (M := M)
  obtain ⟨r⟩ := retraction e
  obtain ⟨g,hg,H,hi,hc⟩ :=
    DegreeCollapse.TripleParameters.exists_embedded_sphere_representative e r f
  obtain ⟨A,ha⟩ := framed_face g hg hc.injective hi
  refine ⟨A,?_⟩
  rw [attaching_core,ha]
  unfold Primitive
  rw [← PeriodTorusHigherHomology.homotopic_homologyMap H]
  exact hp

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.attaching_core
#print axioms S3xS3.Analysis.Surgery.primitive_face
