module
public import SmallTriangles

/-! Extending edge integrals across punctures via small chains. -/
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

theorem integrate_path (b : One X G) {x y : X} (p : Path x y) :
    (integrate b).hom (pathChain p) = b p.toContinuousMap := by
  change chainLiftTo X 1 G _ (simplexChain X 1 (pathSimplex p)) = _
  rw [chainLiftTo_simplex, simplexPath_pathSimplex]
  rfl

private theorem sum_zero {K L : ChainComplex AddCommGrpCat ℕ}
    (φ : K ⟶ L) [QuasiIso φ] [Subsingleton (L.homology 1)] (a : L.X 1 ⟶ AddCommGrpCat.of G)
    (ha : φ.f 2 ≫ L.d 2 1 ≫ a = 0) (z : K.X 1) (hz : (K.d 1 0).hom z = 0) :
    a.hom ((φ.f 1).hom z) = 0 := by
  have he := (exactAt_iff_of_quasiIsoAt φ 1).mpr
    ((L.exactAt_iff_isZero_homology 1).mpr (AddCommGrpCat.isZero_of_subsingleton _))
  rw [K.exactAt_iff' 2 1 0 (by simp) (by simp), ShortComplex.ab_exact_iff] at he
  obtain ⟨c,rfl⟩ := he z hz
  rw [φ.comm_assoc] at ha
  exact ConcreteCategory.congr_hom ha c

private theorem small_cycles [ContractibleSpace X] (b : One X G) (U : X → Set X)
    (ho : ∀ x, IsOpen (U x)) (hu : ∀ x, x ∈ U x)
    (h : ∀ x (σ : C(simplex 2, X)), (∀ t, σ t ∈ U x) → δ b σ = 0)
    (x : X) (c : chains (U x) 1) (hc : boundaryOne (U x) c = 0) :
    (integrate b).hom (((chainMap (ContinuousMap.subtypeVal (U x))).f 1).hom c) = 0 := by
  let K := coverSmallIntegralSingularChainComplex (TopCat.of X) U
  let B := coverSmallSingularSubcomplex (TopCat.of X) U
  let f := TopCat.toSSet.map (topologicalSubsetInclusion (TopCat.of X) (U x))
  have hf : SSet.Subcomplex.range f ≤ B := le_iSup
    (fun y ↦ SSet.Subcomplex.range (TopCat.toSSet.map
      (topologicalSubsetInclusion (TopCat.of X) (U y)))) x
  let ψ : integralChains (U x) ⟶ K :=
    SSet.chainComplexMap (SSet.Subcomplex.lift f hf) (AddCommGrpCat.of ℤ)
  let φ : K ⟶ integralChains X := coverSmallIntegralSingularChainInclusion (TopCat.of X) U
  have he : chainMap (ContinuousMap.subtypeVal (U x)) = ψ ≫ φ :=
    ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).map_comp
      (SSet.Subcomplex.lift f hf) B.ι
  have hc' : (K.d 1 0).hom ((ψ.f 1).hom c) = 0 := by
    have hv : (K.d 1 0).hom ((ψ.f 1).hom c) = (ψ.f 0).hom (boundaryOne _ c) :=
      ConcreteCategory.congr_hom (ψ.comm 1 0) c
    rw [hv,hc,map_zero]
  have hw : ⋃ y, U y = univ := eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨y,hu y⟩
  let _ : QuasiIso φ := coverSmallChainQuasiIsomorphism_of_openCover (TopCat.of X) U ho hw
  let _ : Subsingleton ((integralChains X).homology 1) :=
    subsingleton_integralSingularHomology_of_contractible 1 one_ne_zero
  have ha : φ.f 2 ≫ (integralChains X).d 2 1 ≫ integrate b = 0 :=
    (small_factor b U 0 h).symm.trans (Limits.comp_zero)
  rw [he]
  exact sum_zero φ (integrate b) ha _ hc'

theorem exact_of_small [ContractibleSpace X] (b : One X G) (U : X → Set X)
    (ho : ∀ x, IsOpen (U x)) (hu : ∀ x, x ∈ U x)
    (h : ∀ x (σ : C(simplex 2, X)), (∀ t, σ t ∈ U x) → δ b σ = 0)
    (x : X) [PathConnectedSpace (U x)] :
    Exact (pull (ContinuousMap.subtypeVal (U x)) b) := by
  let o := (⟨x,hu x⟩ : U x)
  let r := PathConnectedSpace.somePath o
  let F := (integrate b).hom.comp ((chainMap (ContinuousMap.subtypeVal (U x))).f 1).hom
  refine ⟨fun y ↦ F (pathChain (r y)), fun p ↦ ?_⟩
  have hc : boundaryOne (U x)
      (pathChain (asPath p) - (pathChain (r (p 1)) - pathChain (r (p 0)))) = 0 := by
    rw [map_sub, map_sub, boundaryOne_pathChain, boundaryOne_pathChain, boundaryOne_pathChain]
    abel
  have he : F (pathChain (asPath p) - (pathChain (r (p 1)) - pathChain (r (p 0)))) = 0 :=
    small_cycles b U ho hu h x _ hc
  rw [map_sub,map_sub,sub_eq_zero] at he
  refine Eq.trans ?_ he
  change b _ = (integrate b).hom ((((chainMap _).f 1).hom
    (simplexChain (U x) 1 (pathSimplex (asPath p)))))
  rw [chainMap_simplex]
  exact (integrate_path b (asPath ((ContinuousMap.subtypeVal (U x)).comp p))).symm


def intoSet {P : Set X} (f : C(Y, X)) (h : ∀ t, f t ∈ P) : C(Y, P) :=
  ⟨fun t ↦ ⟨f t, h t⟩, f.continuous.subtype_mk _⟩

def extendZero {P : Set X} (b : One P G) : One X G := by
  classical
  exact fun p ↦ if h : ∀ t, p t ∈ P then b (intoSet p h) else 0

theorem extendZero_pull {P : Set X} (b : One P G) :
    pull (ContinuousMap.subtypeVal P) (extendZero b) = b := by
  funext p
  unfold pull extendZero
  rw [dite_eq_left (show ∀ t, ((ContinuousMap.subtypeVal P).comp p) t ∈ P from
    fun t ↦ (p t).property)]
  rfl

theorem removable [ContractibleSpace X] {P : Set X} [PathConnectedSpace P]
    (hP : IsOpen P) {b : One P G} (hb : Closed b) (a : P → G)
    (ha : ∀ x ∉ P, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ p : C(I, P), (∀ t, (p t).val ∈ V) → b p = grad a p) :
    Exact b := by
  classical
  let c := extendZero (b - grad a)
  have hc : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (x ∈ P → V = P) ∧
      ∀ σ : C(simplex 2, X), (∀ t, σ t ∈ V) → δ c σ = 0 := by
    intro x
    by_cases hx : x ∈ P
    · refine ⟨P,hP,hx,fun _ ↦ rfl,fun σ hσ ↦ ?_⟩
      change δ (pull (ContinuousMap.subtypeVal P) c) (intoSet σ hσ) = 0
      rw [show pull (ContinuousMap.subtypeVal P) c = b - grad a from extendZero_pull _,
        δ_sub, hb, grad_closed, sub_self]
    obtain ⟨V,hV,hxV,hv⟩ := ha x hx
    refine ⟨V,hV,hxV,fun h ↦ (hx h).elim,fun σ hσ ↦ ?_⟩
    have he (i : Fin 3) : c (edge σ i) = 0 := by
      unfold c extendZero
      split
      · next h =>
          exact sub_eq_zero.mpr (hv (intoSet (edge σ i) h) (fun t ↦
            hσ (simplexFace 1 i (Convexity.StdSimplex.homeomorphI.symm t))))
      · rfl
    rw [δ, he, he, he, sub_self, add_zero]
  choose U ho hu hp ht using hc
  let o := Classical.arbitrary P
  have he : U o.val = P := hp _ o.property
  have hd : Exact (pull (ContinuousMap.subtypeVal P) c) := by
    have h' : PathConnectedSpace (U o.val) := he.symm ▸ ‹PathConnectedSpace P›
    have h₁ := exact_of_small c U ho hu ht o.val
    rwa [he] at h₁
  unfold c at hd
  rw [extendZero_pull] at hd
  obtain ⟨u,hu'⟩ := hd
  refine ⟨fun x ↦ u x + a x, fun p ↦ ?_⟩
  have he' : b p - grad a p = grad u p := hu' p
  rw [sub_eq_iff_eq_add.mp he']
  change (u (p 1) - u (p 0)) + (a (p 1) - a (p 0)) =
    (u (p 1) + a (p 1)) - (u (p 0) + a (p 0))
  abel

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.exact_of_small
#print axioms S3xS3.Analysis.Cochains.removable
