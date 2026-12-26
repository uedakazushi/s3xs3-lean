module
public import HandlePair
public import DimensionBound
public import LocalDual
public import ModelPoincare

/-! Poincaré duality on the outgoing boundary, including the torsion in degree two. -/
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
  [IsManifold (𝓡 6) ∞ M] [T2Space M]

variable [CompactSpace M] [SimplyConnectedSpace M]

def duality (M : Type) [TopologicalSpace M] [ChartedSpace (Vector 6) M]
    [IsManifold (𝓡 6) ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] :
    IntegralPoincareUCTData.Six M := by
  let _ := ChartedSpace.secondCountable_of_sigmaCompact (Vector 6) M
  have h : Module.finrank ℝ (Vector 6) = 6 := finrank_euclideanSpace_fin
  change IntegralPoincareUCTData 6 M
  exact h ▸ SmoothManifold.integralPoincareUCT (Vector 6) M inferInstance inferInstance

def degreeZero (M : Type) [TopologicalSpace M] [SimplyConnectedSpace M] :
    IntegralSingularHomology 0 M ≃+ ℤ :=
  (asIso ((TopCat.of M).singularHomology₀ε (AddCommGrpCat.of ℤ))).addCommGroupIsoToAddEquiv

theorem degreeOne (M : Type) [TopologicalSpace M] [SimplyConnectedSpace M] :
    Subsingleton (IntegralSingularHomology 1 M) := by
  let x := Classical.arbitrary M
  have h := (Hurewicz.Chains.hurewiczPi1_surjective x).subsingleton
  exact Multiplicative.ofAdd.injective.subsingleton

theorem no_cyclic [Subsingleton (IntegralSingularHomology 4 M)] :
    ¬ Nonempty (SingularHomology M 2 ≃ₗ[ℤ] ℤ) := by
  let _ := degreeOne M
  let e : IntegralSingularHomology 4 M ≃+ (IntegralSingularHomology 2 M →+ ℤ) :=
    (duality M).complementEquivDual 2 (by norm_num) (fun i hi ↦ by
      change i < 2 at hi
      interval_cases i
      · exact Module.Free.of_equiv' (inferInstance : Module.Free ℤ ℤ)
          (degreeZero M).symm.toIntLinearEquiv
      · infer_instance)
  have h : Subsingleton (IntegralSingularHomology 2 M →+ ℤ) := e.symm.injective.subsingleton
  rintro ⟨f⟩
  let g := (Six.homologyComparison M 2).symm.trans f
  have hz := DFunLike.congr_fun (h.elim g.toAddMonoidHom 0) (g.symm 1)
  exact one_ne_zero (α := ℤ) ((g.apply_symm_apply 1).symm.trans hz)

theorem degreeTwo [Subsingleton (IntegralSingularHomology 3 M)]
    [Subsingleton (IntegralSingularHomology 4 M)] :
    Subsingleton (IntegralSingularHomology 2 M) := by
  obtain ⟨e⟩ := PoincareDuality.nonempty_addEquiv_of_simplyConnected (Vector 6) M 4 2
    (by rw [finrank_euclideanSpace_fin])
  let _ := cohomology_succ M 3
  exact e.symm.injective.subsingleton


theorem sphere_homology [Subsingleton (IntegralSingularHomology 3 M)]
    [Subsingleton (IntegralSingularHomology 4 M)] (k : ℕ) :
    Nonempty (IntegralSingularHomology k M ≃+ IntegralSingularHomology k SixSphere) := by
  have h₀ := degreeZero M
  have h₁ := degreeOne M
  by_cases hk0 : k = 0
  · subst k
    exact ⟨h₀.trans sixSphere_integralSingularHomology_zero_equiv_integer.symm⟩
  by_cases hk6 : k = 6
  · subst k
    exact ⟨(IntegralPoincareUCTData.Six.homologySixEquivInt (duality M) h₀).trans
      (Classical.choice sixSpherePositiveHomologyInputs.degreeSix).symm⟩
  have h : Subsingleton (IntegralSingularHomology k M) := by
    by_cases hk : 6 < k
    · exact above_dimension (E := Vector 6) k (by rwa [finrank_euclideanSpace_fin]) M
    have hk' : k < 6 := by omega
    interval_cases k
    · contradiction
    · exact h₁
    · exact degreeTwo
    · infer_instance
    · infer_instance
    · exact IntegralPoincareUCTData.Six.subsingleton_homology_five (duality M) h₀ h₁
  let _ := sixSpherePositiveHomologyInputs.otherDegrees k hk0 hk6
  let _ : Unique (IntegralSingularHomology k M) := uniqueOfSubsingleton 0
  let _ : Unique (IntegralSingularHomology k SixSphere) := uniqueOfSubsingleton 0
  exact ⟨AddEquiv.ofUnique⟩

theorem newHomology {R X : Type} [TopologicalSpace R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Subsingleton (IntegralSingularHomology 2 X)]
    [Subsingleton (IntegralSingularHomology 4 X)]
    (D : SurgeryBoundaryPair (Vector 4) (Vector 3) R X M)
    (hp : Primitive D.attachingSphere) (k : ℕ) :
    Nonempty (IntegralSingularHomology k M ≃+ IntegralSingularHomology k SixSphere) := by
  let _ := (Six.homologyComparison X 2).injective.subsingleton
  let _ := (Six.homologyComparison X 4).injective.subsingleton
  let _ := newFour D hp
  let _ := (Six.homologyComparison M 4).symm.injective.subsingleton
  let _ := newThree D hp no_cyclic
  let _ := (Six.homologyComparison M 3).symm.injective.subsingleton
  exact sphere_homology k

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.duality
#print axioms S3xS3.Analysis.Surgery.degreeOne
#print axioms S3xS3.Analysis.Surgery.no_cyclic
#print axioms S3xS3.Analysis.Surgery.degreeTwo
#print axioms S3xS3.Analysis.Surgery.sphere_homology
#print axioms S3xS3.Analysis.Surgery.newHomology
