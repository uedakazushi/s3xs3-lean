module
public import SphereSixComplex.Prerequisites.Topology.SingularHomology.UniversalCoefficients
public import Wikipedia.HopfProblem.SingularCohomologyFreeEvaluationLocal

/-! Integral cohomology in one degree. Only the preceding homology needs to be free. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open CategoryTheory SphereSixComplex
open Wikipedia.HopfProblem
open Wikipedia.HopfProblem.SingularCohomologyFree.LocalEvaluation
open DifferentialGeometry.Topology
namespace Surgery

private theorem regular_boundary (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    [∀ i, Module.Free ℤ (K.X i)] (n : ℕ) [Module.Free ℤ (K.homology n)] :
    ∃ s : K.X n ⟶ K.X (n+1), K.d (n+1) n ≫ s ≫ K.d (n+1) n = K.d (n+1) n := by
  let _ := outgoingImage_projective K n
  let _ : Module.Projective ℤ (IncomingImage K n) :=
    SingularCohomologyFreeEvaluation.submodule_projective_int (IncomingImage K n)
  obtain ⟨r,hr⟩ := exists_boundary_retraction K n
  let q := (K.d (n+1) n).hom.rangeRestrict
  obtain ⟨t,ht⟩ := exists_section q
    (LinearMap.range_eq_top.mp (K.d (n+1) n).hom.range_rangeRestrict)
  refine ⟨ModuleCat.ofHom (t.comp r),?_⟩
  ext x
  change (q (t (r (q x)))).val = (q x).val
  rw [ht,hr]

theorem cohomology_succ (X : Type) [TopologicalSpace X] (n : ℕ)
    [Module.Free ℤ (IntegralSingularHomology n X)]
    [Subsingleton (IntegralSingularHomology (n+1) X)] :
    Subsingleton (IntegralSingularCohomology (n+1) X) := by
  let K := integralSingularChains X
  let _ := IntegralSingularComparison.free_homology X n
  obtain ⟨s,hs⟩ := regular_boundary K n
  let _ : IsSplitMono (Abelian.factorThruCoimage
      (K.d (n+1) ((ComplexShape.down ℕ).next (n+1)))) :=
    by rw [ChainComplex.next_nat_succ]; exact isSplitMono_factorThruCoimage_of_regular _ s hs
  let _ := (IntegralSingularComparison.homologyDualEquiv X (n+1)).injective.subsingleton
  let _ := (TauCeti.ChainComplex.kronecker_injective_of_isSplitMono
    (k := ℤ) (X := K) (Y := ModuleCat.of ℤ (ULift.{0} ℤ)) (n+1)).subsingleton
  exact (IntegralSingularComparison.linearYonedaCohomologyEquiv X (n+1)).symm.injective.subsingleton

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.cohomology_succ
