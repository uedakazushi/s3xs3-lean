module
public import OrbitPrimitive
public import DifferentialGeometry.Topology.Simplex.Coordinates

/-! The lifted primitive descends to the regular core on every singular triangle. -/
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

open SphereSixComplex.StandardCircleHomologyLiftDegree

def openPart := Set.range S.coreMap

theorem openPart_open : IsOpen S.openPart := S.core_openEmbedding.isOpen_range

theorem openPart_dense : Dense S.openPart := S.core_dense

theorem marked_mem (x) : S.marked x ∈ S.openPart :=
  ⟨⟨S.regularPoint x,x.1.property⟩,rfl⟩

variable {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

theorem torus_lift (p : C(Y,UnitAddTorus (Fin 4))) :
    ∃ q : C(Y,Fin 4 → ℝ), ∀ x, modOne (q x) = p x := by
  let o := Classical.arbitrary Y
  obtain ⟨r,hr⟩ := modOne_quotient.surjective (p o)
  let f (i : Fin 4) : C(Y,AddCircle (1:ℝ)) :=
    ⟨fun x ↦ p x i,(continuous_apply i).comp p.continuous⟩
  have h (i : Fin 4) := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    (f i) o (r i) (congrFun hr i)
  choose q hq using fun i ↦ (h i).exists
  exact ⟨ContinuousMap.pi q,fun x ↦ funext (fun i ↦ congrFun (hq i).2 x)⟩

theorem raw_lift (p : C(Y,S.Regular)) :
    ∃ q : C(Y,U × (ℂ × ℂ)), ∀ x, S.raw (q x).1 (q x).2 = p x := by
  let o := Classical.arbitrary Y
  obtain ⟨z,w,hw⟩ := S.raw_surj (p o)
  obtain ⟨F,⟨_,hf⟩,_⟩ := S.forget_cover.isCoveringMap.existsUnique_continuousMap_lifts
    p o (S.point z w) hw
  let f : C(Y, U × UnitAddTorus (Fin 4)) :=
    ⟨fun y ↦ S.family.trivialization (F y),S.family.trivialization.continuous.comp F.continuous⟩
  obtain ⟨u,hu⟩ := torus_lift (ContinuousMap.snd.comp f)
  let q : C(Y,U × (ℂ × ℂ)) :=
    ⟨fun y ↦ S.family.coverEquiv ((f y).1,u y),
      S.family.coverEquiv.continuous.comp (f.continuous.fst.prodMk u.continuous)⟩
  refine ⟨q,fun x ↦ ?_⟩
  have he : S.point (q x).1 (q x).2 = F x := by
    apply S.family.trivialization.injective
    change S.family.project (S.family.coverEquiv ((f x).1,u x)) = f x
    unfold Family.project
    rw [Function.comp_apply,Homeomorph.symm_apply_apply]
    exact Prod.ext rfl (hu x)
  change S.forget (S.point _ _) = _
  rw [he]
  exact congrFun hf x

theorem marked_lift (p : C(Y,S.Model)) (h : ∀ y, p y ∈ S.openPart) :
    ∃ q : C(Y,S.Vectors), S.marked.comp q = p := by
  choose f hf using h
  have hc : Continuous f := S.core_openEmbedding.toIsEmbedding.continuous_iff.mpr
    (p.continuous.congr (fun y ↦ (hf y).symm))
  obtain ⟨q,hq⟩ := S.raw_lift ((ContinuousMap.subtypeVal S.coreSet).comp ⟨f,hc⟩)
  have he (y) : (q y).1 ∈ S.active := by
    rw [S.active_iff _ (q y).2,hq]
    exact (f y).property
  refine ⟨⟨fun y ↦ (⟨(q y).1,he y⟩,(q y).2),
    (q.continuous.fst.subtype_mk _).prodMk q.continuous.snd⟩,?_⟩
  exact ContinuousMap.ext (fun y ↦ (congrArg S.embed (hq y)).trans (hf y))

namespace RadialPrimitive.Splitting
variable {S} {ω : Two S.Model G} {P : S.RadialPrimitive ω} (K : P.Splitting)

/-- Edges with no marked lift are assigned zero provisionally. -/
def baseEdge : One S.Model G := by
  classical
  exact fun p ↦ if h : ∃ q, S.marked.comp q = p then K.corrected h.choose else 0

theorem baseEdge_pull (hk : K.Equivariant) : pull S.marked K.baseEdge = K.corrected := by
  funext p
  have h : ∃ q, S.marked.comp q = S.marked.comp p := ⟨p,rfl⟩
  unfold pull baseEdge
  rw [dite_eq_left h]
  exact K.independent hk h.choose p (DFunLike.congr_fun h.choose_spec)

theorem baseEdge_eq (hk : K.Equivariant) (σ : C(simplex 2,S.Model))
    (hσ : ∀ t, σ t ∈ S.openPart) : δ K.baseEdge σ = ω σ := by
  let _ := simplex_simplyConnected 2
  obtain ⟨p,rfl⟩ := S.marked_lift σ hσ
  rw [← δ_pull, K.baseEdge_pull hk, K.corrected_primitive]

end RadialPrimitive.Splitting

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.torus_lift
#print axioms S3xS3.Analysis.Six.raw_lift
#print axioms S3xS3.Analysis.Six.marked_lift
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.baseEdge_eq
