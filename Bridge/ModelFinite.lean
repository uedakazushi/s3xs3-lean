module
public import ModelHtwo
public import SphereSixComplex.Prerequisites.Topology.SingularHomology.ModuleComparison
public import Wikipedia.HopfProblem.DegreeCollapseCompactHomologyFinite

/-! Finite generation of the middle homology via the existing compact Morse theorem. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Six
local notation "W" => ℂ × ℂ
local notation "I" => unitInterval
variable (S : Six) {G : Type} [AddCommGroup G]

open scoped ContDiff Manifold
open Manifold SphereSixComplex
open Wikipedia.HopfProblem.DegreeCollapse.MorseFiniteness

theorem realManifold : IsManifold S3xS3.R ∞ S.Model :=
  isManifoldRealOfComplex (inferInstance : IsManifold S3xS3.I ∞ S.Model)

open Wikipedia.HopfProblem.SingularMayerVietoris

open CategoryTheory AlgebraicTopology

def homologyComparison (X : Type) [TopologicalSpace X] (k : ℕ) :
    SingularHomology X k ≃ₗ[ℤ] IntegralSingularHomology k X :=
  by
    let F := forget₂ (ModuleCat ℤ) AddCommGrpCat
    let K := Wikipedia.HopfProblem.FirstHurewicz.singularComplex X
    let e := (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℤ ℤ)).app
      (TopCat.toSSet.obj (TopCat.of X))
    let a : SingularHomology X k ≃+ IntegralSingularHomology k X :=
      (((K.sc k).mapHomologyIso F).symm ≪≫
        HomologicalComplex.homologyMapIso e k).addCommGroupIsoToAddEquiv
    let f := (IntegralSingularComparison.intLinearMapAddEquiv (SingularHomology X k)
      (ModuleCat.of ℤ (IntegralSingularHomology k X))).symm a.toAddMonoidHom
    exact LinearEquiv.ofBijective f a.bijective

theorem hThree_finite : Module.Finite ℤ (S.Homology 3) := by
  let _ := S.model_hausdorff
  let _ := S.realManifold
  let _ := compactManifold_middleHomology_finite ComplexModel S.Model
  exact Module.Finite.equiv (homologyComparison S.Model 3)

theorem finite_homology (k : ℕ) : Module.Finite ℤ (S.Homology k) := by
  let _ := S.model_hausdorff
  let _ := S.realManifold
  match k with
  | 0 => exact Module.Finite.equiv S.hZero.symm.toIntLinearEquiv
  | 1 =>
    let _ := S.hOne
    infer_instance
  | k+2 =>
    let _ := compactManifold_higherHomology_finite ComplexModel S.Model (k+1) (by omega)
    exact Module.Finite.equiv (homologyComparison S.Model (k+2))

theorem hThree_free : Module.Free ℤ (S.Homology 3) := by
  let _ := S.hThree_finite
  let _ := S.hThree_free_of_torsion
  infer_instance

def middleBasis (hχ : integralHomologyEulerCharacteristicSix S.Model = 0) :
    Module.Basis (Fin 2) ℤ (S.Homology 3) := by
  let _ := S.hThree_finite
  exact S.hThree_basis S.hTwo hχ

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.homologyComparison
#print axioms S3xS3.Analysis.Six.hThree_finite
#print axioms S3xS3.Analysis.Six.finite_homology
#print axioms S3xS3.Analysis.Six.hThree_free
#print axioms S3xS3.Analysis.Six.middleBasis
