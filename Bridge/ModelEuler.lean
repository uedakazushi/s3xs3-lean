module
public import BroadEuler
public import ThinStrata
public import CoreEuler
public import DimensionBound

/-! Integral homology of the compact volume model, including a free pair of middle generators. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet


open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap
open SphereSixComplex

namespace Six
variable (S : Six)

theorem model_metrizable : TopologicalSpace.MetrizableSpace S.Model := by
  let _ := S.model_hausdorff
  let _ := S.model_second_countable
  infer_instance

theorem end_preserves [OpenBound S.Model] (e : EndIndex) :
    Stratum.Preserves S.openPart (S.endSet e) := by
  let _ := S.model_metrizable
  cases e with
  | none => exact S.ordinary_preserves
  | some j =>
    cases j using Fin.lastCases with
    | last => exact S.broad_preserves
    | cast i => exact S.thin_preserves i

theorem euler_zero : integralHomologyEulerCharacteristicSix S.Model = 0 := by
  let _ : OpenBound S.Model := ⟨fun _ ↦ S.open_bound⟩
  have he := (Stratum.finite S.openPart_open S.core_euler S.endSet_disjoint
    S.endSet_pairwise S.end_preserves).2
  rw [S.endSet_cover] at he
  exact (he.homeo (Homeomorph.Set.univ _)).eq

def hThree : Module.Basis (Fin 2) ℤ (S.Homology 3) := S.middleBasis S.euler_zero

theorem hThree_rank_two : Module.finrank ℤ (S.Homology 3) = 2 := by
  rw [Module.finrank_eq_card_basis S.hThree,Fintype.card_fin]

end Six

/-- The unconditional model has the integral homology groups of the sphere product. -/
theorem homology_volume_model :
    ∃ S : Six, SimplyConnectedSpace S.Model ∧ CompactSpace S.Model ∧ T2Space S.Model ∧
      SecondCountableTopology S.Model ∧ HasTrivialCanonicalBundle S.Model ∧
      Nonempty (S.Homology 0 ≃+ ℤ) ∧ Subsingleton (S.Homology 1) ∧
      Subsingleton (S.Homology 2) ∧ Nonempty (S.Homology 3 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
      Subsingleton (S.Homology 4) ∧ Subsingleton (S.Homology 5) ∧
      Nonempty (S.Homology 6 ≃+ ℤ) ∧ (∀ k, 6 < k → Subsingleton (S.Homology k)) := by
  obtain ⟨S⟩ := Six.exists_six
  exact ⟨S,S.simply,S.compact,S.model_hausdorff,S.model_second_countable,S.volume,⟨S.hZero⟩,
    S.hOne,S.hTwo,⟨S.hThree.equivFun⟩,S.hFour_vanish,S.hFive,⟨S.hSix⟩,
    S.finite_six.subsingleton_homology_of_six_lt⟩

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.model_metrizable
#print axioms S3xS3.Analysis.Six.euler_zero
#print axioms S3xS3.Analysis.Six.hThree
#print axioms S3xS3.Analysis.Six.hThree_rank_two
#print axioms S3xS3.Analysis.homology_volume_model
