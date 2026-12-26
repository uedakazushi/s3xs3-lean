module
public import UniversalTwo
public import SphereSixComplex.Prerequisites.Topology.SingularHomology.Excision.OpenCover

/-! A small-triangle criterion for vanishing of integral second homology. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.Hurewicz.Chains
open SphereSixComplex.StandardCircleHomologyLiftDegree
open scoped Topology ContinuousMap

namespace Cochains

local notation "I" => unitInterval
variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup G]

open CategoryTheory AlgebraicTopology Set

/-- A single edge function, satisfying the equation on all triangles small for some open cover. -/
def LocallyPrimitive (ω : Two X G) : Prop :=
  ∃ b : One X G, ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∀ σ : C(simplex 2, X), (∀ t, σ t ∈ V) → δ b σ = ω σ

private def integrate (b : One X (Coeff X)) : chains X 1 ⟶ (integralChains X).opcycles 2 :=
  AddCommGrpCat.ofHom (chainLiftTo X 1 (Coeff X) (fun p ↦ b (simplexPath p).toContinuousMap))

private theorem integrate_boundary (b : One X (Coeff X)) (σ : C(simplex 2, X)) :
    (integrate b).hom (boundaryTwo X (simplexChain X 2 σ)) = δ b σ := by
  change chainLiftTo X 1 (Coeff X) _ _ = _
  rw [boundaryTwo_simplex, map_add, map_sub, chainLiftTo_simplex, chainLiftTo_simplex,
    chainLiftTo_simplex]
  rfl

private theorem small_factor (b : One X (Coeff X)) (U : X → Set X)
    (h : ∀ x (σ : C(simplex 2, X)), (∀ t, σ t ∈ U x) → δ b σ = universal X σ) :
    let φ := SSet.chainComplexMap (coverSmallSingularSubcomplex (TopCat.of X) U).ι
      (AddCommGrpCat.of ℤ)
    φ.f 2 ≫ (integralChains X).pOpcycles 2 =
      φ.f 2 ≫ (integralChains X).d 2 1 ≫ integrate b := by
  dsimp only
  apply SSet.chainComplex_hom_ext
  intro s
  rw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
  apply AddCommGrpCat.int_hom_ext
  obtain ⟨t,ht⟩ := s
  change t ∈ (coverSmallSingularSubcomplex (TopCat.of X) U).obj _ at ht
  unfold coverSmallSingularSubcomplex at ht
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at ht
  obtain ⟨x,τ,rfl⟩ := ht
  let σ : C(simplex 2, X) := (ContinuousMap.subtypeVal (U x)).comp
    (singularSimplexContinuousMapEquiv (TopCat.of (U x)) (.op (.mk 2)) τ)
  have hs : ∀ t, σ t ∈ U x := fun t ↦
    (singularSimplexContinuousMapEquiv (TopCat.of (U x)) (.op (.mk 2)) τ t).property
  exact ((integrate_boundary b σ).trans (h x σ hs)).symm

private theorem vanish {K L : ChainComplex AddCommGrpCat ℕ} (φ : K ⟶ L) [QuasiIso φ]
    (a : L.X 1 ⟶ L.opcycles 2) (h : φ.f 2 ≫ L.pOpcycles 2 = φ.f 2 ≫ L.d 2 1 ≫ a) :
    Subsingleton (L.homology 2) := by
  have he : 𝟙 (L.homology 2) = 0 := by
    rw [← cancel_epi (HomologicalComplex.homologyMap φ 2), Category.comp_id,
      Limits.comp_zero, ← cancel_epi (K.homologyπ 2), Limits.comp_zero,
      ← cancel_mono (L.homologyι 2), Limits.zero_comp,
      HomologicalComplex.homologyπ_naturality, Category.assoc,
      HomologicalComplex.homology_π_ι, HomologicalComplex.cyclesMap_i_assoc, h,
      φ.comm_assoc, K.iCycles_d_assoc, Limits.zero_comp]
  exact AddCommGrpCat.subsingleton_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr he)

/-- Small primitives suffice to annihilate *integral* second homology, including torsion. -/
theorem hTwo_of_local (h : LocallyPrimitive (universal X)) :
    Subsingleton (IntegralSingularHomology 2 X) := by
  obtain ⟨b,hb⟩ := h
  choose U ho hu ht using hb
  have hc : ⋃ x, U x = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hu x⟩
  let φ : coverSmallIntegralSingularChainComplex (TopCat.of X) U ⟶ integralChains X :=
    coverSmallIntegralSingularChainInclusion (TopCat.of X) U
  let _ : QuasiIso φ := coverSmallChainQuasiIsomorphism_of_openCover (TopCat.of X) U ho hc
  exact vanish (L := integralChains X) φ (integrate b) (small_factor b U ht)

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.hTwo_of_local
