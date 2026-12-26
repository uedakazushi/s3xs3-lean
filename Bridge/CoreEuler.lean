module
public import PlaneCuts
public import CorePrimitive

/-! Triviality over convex cuts of the punctured line and Euler characteristic of the core. -/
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

open SphereSixComplex.StandardTorusHomology

def missing : Set ℂ := insert 0 {z | Belyi.D.eval z = 0}

theorem missing_finite : missing.Finite :=
  Finite.insert _ (finite_coe_iff.mp (Finite.of_equiv _ Sheet.poles))

def coreBase (x : S.coreSet) := S.baseX x.val

theorem coreBase_cont : Continuous S.coreBase :=
  S.baseX_continuous.comp continuous_subtype_val

theorem coreBase_avoids (x) : S.coreBase x ∉ missing :=
  fun h ↦ h.elim x.property (S.regularBase x.val).property

theorem convex_lift (V : Set ℂ) (ho : IsOpen V) (hc : Convex ℝ V) (hn : V.Nonempty)
    (hv : V ⊆ missingᶜ) :
    ∃ u : V → ℍ, Topology.IsOpenEmbedding u ∧ ∀ t, (S.M.projection (u t)).val = t.val := by
  let _ := hc.contractibleSpace hn
  let _ := ho.locallyPathConnectedSpace
  let f : C(V,baseSet) := ⟨fun t ↦ ⟨t.val,fun e ↦ hv t.property (Or.inr e)⟩,
    continuous_subtype_val.subtype_mk _⟩
  let t := Classical.arbitrary V
  obtain ⟨z,hz⟩ := S.M.projection_open.surjective (f t)
  obtain ⟨u,⟨_,hu⟩,_⟩ :=
    S.M.covering.isCoveringMap.existsUnique_continuousMap_lifts f t z hz
  have hf : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_comp _ base_open.isOpenEmbedding_subtypeVal
      ho.isOpenEmbedding_subtypeVal
  refine ⟨u,S.M.covering.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ u.continuous,?_⟩
  · rwa [hu]
  · exact fun t ↦ congrArg Subtype.val (congrFun hu t)

theorem core_product (V : Set ℂ) (ho : IsOpen V) (hc : Convex ℝ V) (hn : V.Nonempty)
    (hv : V ⊆ missingᶜ) : Nonempty ((V × StdTorus 4) ≃ₜ (S.coreBase ⁻¹' V)) := by
  obtain ⟨u,hu,he⟩ := S.convex_lift V ho hc hn hv
  let f := fun p : V × StdTorus 4 ↦ S.productChart.symm (u p.1,p.2)
  have hf : Topology.IsOpenEmbedding f :=
    S.productChart.symm.isOpenEmbedding.comp
      (hu.prodMap (Homeomorph.refl (StdTorus 4)).isOpenEmbedding)
  have hp (p) : S.pi₁ (f p) = u p.1 :=
    congrArg Prod.fst (S.productChart.apply_symm_apply (u p.1,p.2))
  let g := S.forget ∘ f
  have hg (p) : S.baseX (g p) = p.1.val := by
    change (S.M.projection (S.pi₁ (f p))).val = _
    rw [hp,he]
  have hi : Function.Injective g := by
    intro p q h
    have hx : p.1 = q.1 := Subtype.ext
      ((hg p).symm.trans ((congrArg S.baseX h).trans (hg q)))
    have hm : S.regularBase (g q) = S.M.projection (u q.1) :=
      congrArg S.M.projection (hp q)
    exact hf.injective ((S.mark hm).unique (show g p = g q ∧ S.pi₁ (f p) = u q.1 from
      ⟨h,by rw [hp,hx]⟩) ⟨rfl,hp q⟩)
  have hgo := (S.forget_cover.isLocalHomeomorph.comp hf.isLocalHomeomorph).isOpenEmbedding_of_injective hi
  have hm (p) : g p ∈ S.coreSet := fun e ↦ hv p.1.property (Or.inl ((hg p).symm.trans e))
  let r : V × StdTorus 4 → S.coreBase ⁻¹' V := fun p ↦
    ⟨⟨_,hm p⟩,show S.baseX (g p) ∈ V by rw [hg]; exact p.1.property⟩
  have hr : Topology.IsOpenEmbedding r :=
    Topology.IsOpenEmbedding.of_comp _
      (S.core_open.isOpenEmbedding_subtypeVal.comp
        (ho.preimage S.coreBase_cont).isOpenEmbedding_subtypeVal) hgo
  refine ⟨hr.toIsEmbedding.toHomeomorphOfSurjective ?_⟩
  intro x
  let t : V := ⟨S.coreBase x.val,x.property⟩
  obtain ⟨y,⟨hy,hz⟩,_⟩ := S.mark (x := x.val.val) (z := u t) (Subtype.ext (he t).symm)
  refine ⟨(t,(S.productChart y).2),Subtype.ext (Subtype.ext ?_)⟩
  change S.forget (S.productChart.symm (u t,(S.productChart y).2)) = _
  rw [← hz,show S.pi₁ y = (S.productChart y).1 from rfl,
    Prod.mk.eta,Homeomorph.symm_apply_apply,hy]

theorem core_euler [OpenBound S.Model] : Euler S.openPart 0 := by
  let _ := OpenBound.of_embedding S.core_openEmbedding
  exact (Euler.punctured_base S.coreBase_cont missing_finite S.coreBase_avoids
    S.core_product).homeo S.core_openEmbedding.toIsEmbedding.toHomeomorph

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.convex_lift
#print axioms S3xS3.Analysis.Six.core_product
#print axioms S3xS3.Analysis.Six.core_euler
