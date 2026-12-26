module
public import ModelEuler
public import Wikipedia.HopfProblem.SecondHurewiczSimplyConnectedIso
public import Wikipedia.NoExoticSixSphere.IntegralSphereHomotopyClass

/-! Native homotopy groups and integral three-sphere representatives of the model. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.SmoothCube
open Wikipedia.HopfProblem Wikipedia.HopfProblem.SingularMayerVietoris

namespace Six
variable (S : Six)

theorem piTwo (x : S.Model) : Subsingleton (π_ 2 S.Model x) := by
  let _ := S.simply
  let _ := S.hTwo
  have h := (SecondHurewicz.SimplyConnected.hurewiczLinearEquiv x).trans
    (homologyComparison S.Model 2)
  exact (h.injective.subsingleton : Subsingleton (Additive (π_ 2 S.Model x)))

def pairCoordinates : SingularHomology S.Model 3 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (homologyComparison S.Model 3).trans S.hThree.equivFun

def piThree (x : S.Model) : Additive (π_ 3 S.Model x) ≃ₗ[ℤ] (Fin 2 → ℤ) := by
  let _ := S.simply
  let _ := S.piTwo x
  exact (ThirdHurewicz.hurewiczLinearEquiv x).trans S.pairCoordinates

theorem sphere_class (a : Fin 2 → ℤ) :
    ∃ f : C(ThreeSphere,S.Model), S.pairCoordinates (integralSphereClass f) = a := by
  let _ := S.simply
  let x := S.zeroSection 0
  let _ := S.piTwo x
  refine ⟨(integralClassRepresentative x (S.pairCoordinates.symm a)).val,?_⟩
  rw [integralSphereClass_representative,LinearEquiv.apply_symm_apply]

theorem primitive_sphere :
    ∃ f : C(ThreeSphere,S.Model), S.pairCoordinates (integralSphereClass f) = ![1,0] :=
  S.sphere_class _

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.piTwo
#print axioms S3xS3.Analysis.Six.piThree
#print axioms S3xS3.Analysis.Six.sphere_class
#print axioms S3xS3.Analysis.Six.primitive_sphere
