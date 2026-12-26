module
public import ModelFinite
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldCompactHomology
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty

/-! Vanishing above the dimension, also on arbitrary open subsets of the model. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

open SphereSixComplex DifferentialGeometry.Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]

theorem above_dimension (k : ℕ) (hk : Module.finrank ℝ E < k) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] :
    Subsingleton (IntegralSingularHomology k M) := by
  have h := integralRelativeHomology_subsingleton_of_finrank_lt k hk (univ : Set M)
    isCompact_univ
  rw [compl_univ] at h
  let _ : Subsingleton (integralSingularHomology k M) :=
    (integralAbsoluteToRelativeEmptyEquiv k M).injective.subsingleton
  exact (IntegralSingularComparison.homologyIso M k).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

theorem open_above_dimension {V : Set X} (hV : IsOpen V)
    (k : ℕ) (hk : Module.finrank ℝ E < k) :
    Subsingleton (IntegralSingularHomology k V) := by
  let _ := above_dimension k hk X
  let _ : Subsingleton (integralSingularHomology k X) :=
    (IntegralSingularComparison.homologyIso X k).addCommGroupIsoToAddEquiv.injective.subsingleton
  have h := integralRelativeHomology_subsingleton_of_finrank_lt
    (k+1) (Nat.lt_succ_of_lt hk) Vᶜ hV.isClosed_compl.isCompact
  rw [compl_compl] at h
  have he (x : integralSingularHomology k V) : x = 0 := by
    obtain ⟨y,rfl⟩ := (integralRelative_exact_subspace k V x).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0,map_zero]
  let _ : Subsingleton (integralSingularHomology k V) :=
    ⟨fun x y ↦ (he x).trans (he y).symm⟩
  exact (IntegralSingularComparison.homologyIso V k).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

theorem complexModel_rank : Module.finrank ℝ ComplexModel = 6 := by
  rw [finrank_real_of_complex]
  norm_num [ComplexModel]

namespace Six
variable (S : Six)

theorem finite_six : IntegralHomologyFiniteSix S.Model where
  finite_homology := S.finite_homology
  subsingleton_homology_of_six_lt k hk := by
    let _ := S.model_hausdorff
    exact above_dimension (E := ComplexModel) k (by rwa [complexModel_rank]) S.Model

theorem open_bound {V : Set S.Model} (hV : IsOpen V) (k : ℕ) (hk : 6 < k) :
    Subsingleton (IntegralSingularHomology k V) := by
  let _ := S.model_hausdorff
  exact open_above_dimension (E := ComplexModel) hV k (by rwa [complexModel_rank])

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.above_dimension
#print axioms S3xS3.Analysis.open_above_dimension
#print axioms S3xS3.Analysis.Six.finite_six
#print axioms S3xS3.Analysis.Six.open_bound
