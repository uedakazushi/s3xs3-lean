module
public import SimplyConnected
public import SphereSixComplex.Prerequisites.Topology.Manifold.ComplexThreefoldHomology
public import SphereSixComplex.Prerequisites.Topology.Hurewicz.Surjective

/-! The first Hurewicz theorem and integral Poincaré duality on the compact model. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open SphereSixComplex
open scoped ContDiff Manifold

namespace Six
variable (S : Six)

abbrev Homology (k : ℕ) := IntegralSingularHomology k S.Model

def duality : IntegralPoincareUCTData.Six S.Model := by
  let _ := S.model_hausdorff
  let _ := S.model_second_countable
  let _ := S.simply
  exact ComplexThreefold.integralPoincareUCT S.Model
    inferInstance S.compact

def hZero : S.Homology 0 ≃+ ℤ := by
  let _ := S.simply
  exact connectedComplexManifoldHomologyZeroEquivInteger S.Model inferInstance

theorem hOne : Subsingleton (S.Homology 1) := by
  let _ := S.simply
  let x := S.zeroSection 0
  have hs := Hurewicz.Chains.hurewiczPi1_surjective x
  constructor
  intro u v
  obtain ⟨a,ha⟩ := hs (Multiplicative.ofAdd u)
  obtain ⟨b,hb⟩ := hs (Multiplicative.ofAdd v)
  have h : a = b := Subsingleton.elim _ _
  exact Multiplicative.ofAdd.injective (ha.symm.trans
    ((congrArg (Hurewicz.Chains.hurewiczPi1 x) h).trans hb))

theorem hFive : Subsingleton (S.Homology 5) :=
  IntegralPoincareUCTData.Six.subsingleton_homology_five S.duality S.hZero S.hOne

def hSix : S.Homology 6 ≃+ ℤ :=
  IntegralPoincareUCTData.Six.homologySixEquivInt S.duality S.hZero

theorem hFour (h : Subsingleton (S.Homology 2)) : Subsingleton (S.Homology 4) :=
  IntegralPoincareUCTData.Six.subsingleton_homology_four S.duality S.hZero S.hOne h

theorem hThree_torsionFree (h : Subsingleton (S.Homology 2)) :
    Module.IsTorsionFree ℤ (S.Homology 3) :=
  IntegralPoincareUCTData.Six.isTorsionFree_homology_three S.duality S.hZero S.hOne h


theorem euler (h : Subsingleton (S.Homology 2)) :
    integralHomologyEulerCharacteristicSix S.Model =
      2 - (Module.finrank ℤ (S.Homology 3) : ℤ) := by
  let _ := S.hOne
  let _ := S.hFour h
  let _ := S.hFive
  have hr₀ : Module.finrank ℤ (S.Homology 0) = 1 := by
    rw [S.hZero.toIntLinearEquiv.finrank_eq]; simp
  have hr₆ : Module.finrank ℤ (S.Homology 6) = 1 := by
    rw [S.hSix.toIntLinearEquiv.finrank_eq]; simp
  unfold integralHomologyEulerCharacteristicSix
  rw [hr₀,hr₆,Module.finrank_eq_zero_of_subsingleton ℤ (S.Homology 1),
    Module.finrank_eq_zero_of_subsingleton ℤ (S.Homology 2),
    Module.finrank_eq_zero_of_subsingleton ℤ (S.Homology 4),
    Module.finrank_eq_zero_of_subsingleton ℤ (S.Homology 5)]
  push_cast
  ring

theorem hThree_rank (h : Subsingleton (S.Homology 2))
    (hχ : integralHomologyEulerCharacteristicSix S.Model = 0) :
    Module.finrank ℤ (S.Homology 3) = 2 := by
  rw [S.euler h] at hχ
  omega


def hThree_basis [Module.Finite ℤ (S.Homology 3)] (h : Subsingleton (S.Homology 2))
    (hχ : integralHomologyEulerCharacteristicSix S.Model = 0) :
    Module.Basis (Fin 2) ℤ (S.Homology 3) := by
  let _ := S.hThree_torsionFree h
  exact Module.finBasisOfFinrankEq ℤ _ (S.hThree_rank h hχ)

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.duality
#print axioms S3xS3.Analysis.Six.hZero
#print axioms S3xS3.Analysis.Six.hOne
#print axioms S3xS3.Analysis.Six.hFive
#print axioms S3xS3.Analysis.Six.hSix
#print axioms S3xS3.Analysis.Six.hFour
#print axioms S3xS3.Analysis.Six.hThree_torsionFree
#print axioms S3xS3.Analysis.Six.euler
#print axioms S3xS3.Analysis.Six.hThree_basis
