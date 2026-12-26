module
public import Periods
public import Mathlib.Topology.Covering.AddCircle

/-! The quotient of the marked family over the affine line minus the
five poles. Properness descends from the marked product. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon.Period

def halfPlane : ℍ ≃ₜ U where
  toFun z := ⟨z,coe_mem z⟩
  invFun z := ⟨z.val,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isEmbedding_coe.continuous.subtype_mk _
  continuous_invFun := isEmbedding_coe.continuous_iff.mpr continuous_subtype_val

@[simp] theorem halfPlane_apply (z : ℍ) : (halfPlane z).val = z := rfl
@[simp] theorem halfPlane_symm (z : U) : (halfPlane.symm z : ℂ) = z.val := rfl

theorem baseMap_smul (g : ModularMatrix) (z : U) :
    halfPlane.symm (baseMap g z) = g • (halfPlane.symm z) := by
  apply UpperHalfPlane.coe_injective
  change mob g (halfPlane.symm z) = _
  exact mob_coe g _

namespace Six
variable (S : Six)

/-- A separate type to make the action depend on the chosen period data. -/
def MarkedSpace := S.family.Total

instance : TopologicalSpace S.MarkedSpace := inferInstanceAs (TopologicalSpace S.family.Total)

def pi₁ : S.MarkedSpace → ℍ := halfPlane.symm ∘ Prod.fst ∘ S.family.trivialization
def point (z : U) (w : ℂ × ℂ) : S.MarkedSpace := Quotient.mk (Setoid.ker S.family.project) (z,w)
def productChart : S.MarkedSpace ≃ₜ ℍ × UnitAddTorus (Fin 4) :=
  S.family.trivialization.trans (halfPlane.symm.prodCongr (Homeomorph.refl _))

@[simp] theorem pi_point (z w) : S.pi₁ (S.point z w) = halfPlane.symm z := rfl

theorem point_surj (x : S.MarkedSpace) : ∃ z w, S.point z w = x := by
  obtain ⟨⟨z,w⟩,he⟩ := Quotient.exists_rep (show S.family.Total from x)
  exact ⟨z,w,he⟩

theorem point_eq (z t w v) :
    S.point z w = S.point t v ↔ z = t ∧ -w + v ∈ lattice z.val S.τ (S.σ z.val) :=
  Quotient.eq.trans (S.family.project_eq _ _)

theorem pi_proper : IsProperMap S.pi₁ :=
  halfPlane.symm.isProperMap.comp S.family.proper_projection

instance : T2Space S.MarkedSpace := S.productChart.symm.t2Space
instance : SecondCountableTopology S.MarkedSpace := S.productChart.secondCountableTopology
instance : LocallyCompactSpace S.MarkedSpace := S.productChart.isOpenEmbedding.locallyCompactSpace

def deck (g : Γ) : S.MarkedSpace ≃ₜ S.MarkedSpace := (S.deckOverlap g).transition

theorem deck_point (g : Γ) (z w) :
    S.deck g (S.point z w) = S.point (baseMap g.val z) (S.fibreMap g z w) := by
  change (S.deckOverlap g).transition (Quotient.mk _ (z,w)) = _
  rw [Family.Overlap.transition_mk,S.lift_eq]
  rfl

instance markedAction : MulAction Γ S.MarkedSpace where
  smul g x := S.deck g x
  one_smul x := by
    obtain ⟨z,w,rfl⟩ := S.point_surj x
    change S.deck 1 (S.point z w) = _
    rw [deck_point,S.fibreMap_one]
    refine congrArg (fun t => S.point t w) ?_
    apply halfPlane.symm.injective
    rw [baseMap_smul,Subgroup.coe_one,one_smul]
  mul_smul g h x := by
    obtain ⟨z,w,rfl⟩ := S.point_surj x
    change S.deck (g*h) (S.point z w) = S.deck g (S.deck h (S.point z w))
    rw [deck_point,deck_point,deck_point,S.fibreMap_mul _ _ z.2]
    apply congrArg₂ S.point
    · apply halfPlane.symm.injective
      rw [baseMap_smul,Subgroup.coe_mul,mul_smul,baseMap_smul,baseMap_smul]
    · rfl

theorem pi_smul (g : Γ) (x : S.MarkedSpace) : S.pi₁ (g • x) = g • S.pi₁ x := by
  obtain ⟨z,w,rfl⟩ := S.point_surj x
  change S.pi₁ (S.deck g _) = _
  rw [deck_point,pi_point,pi_point,baseMap_smul]
  rfl

instance : ContinuousConstSMul Γ S.MarkedSpace := ⟨fun g => (S.deck g).continuous⟩

instance : IsCancelSMul Γ S.MarkedSpace where
  right_cancel' g h x he := by
    apply IsCancelSMul.right_cancel' g h (S.pi₁ x)
    rw [← pi_smul,← pi_smul,he]

instance markedProper : ProperlyDiscontinuousSMul Γ S.MarkedSpace where
  finite_disjoint_inter_image {K L} hK hL := by
    have hc := S.pi_proper.continuous
    have h : {g : Γ | ((g • ·) '' (S.pi₁ '' K) ∩ S.pi₁ '' L).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hK.image hc) (hL.image hc)
    refine h.subset ?_
    rintro g ⟨_,⟨x,hx,rfl⟩,hy⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,(S.pi_smul g x).symm⟩,_,hy,rfl⟩

instance : ProperSMul Γ S.MarkedSpace :=
  properlyDiscontinuousSMul_iff_properSMul.mp S.markedProper

abbrev Regular := Quotient (MulAction.orbitRel Γ S.MarkedSpace)
def forget : S.MarkedSpace → S.Regular := Quotient.mk _

theorem forget_cover : IsQuotientCoveringMap S.forget Γ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem hausdorff : T2Space S.Regular := inferInstance


instance countable_atlas : SecondCountableTopology S.Regular :=
  ContinuousConstSMul.secondCountableTopology

theorem forget_eq {x y : S.MarkedSpace} :
    S.forget x = S.forget y ↔ ∃ g : Γ, g • y = x :=
  S.forget_cover.apply_eq_iff_mem_orbit.trans MulAction.mem_orbit_iff

theorem forget_smul (g : Γ) (x : S.MarkedSpace) : S.forget (g • x) = S.forget x :=
  S.forget_eq.mpr ⟨g,rfl⟩

def regularBase : S.Regular → baseSet :=
  Quotient.lift (S.M.projection ∘ S.pi₁) (by
    intro x y h
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact S.M.covering.apply_eq_iff_mem_orbit.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g,(S.pi_smul g y).symm⟩))

@[simp] theorem regularBase_forget (x : S.MarkedSpace) :
    S.regularBase (S.forget x) = S.M.projection (S.pi₁ x) := rfl

theorem base_continuous : Continuous S.regularBase :=
  S.forget_cover.toIsQuotientMap.continuous_iff.mpr
    (S.M.projection_open.continuous.comp S.pi_proper.continuous)

/-- One lift of a base point marks the whole fibre uniquely. -/
theorem mark {x : S.Regular} {z : ℍ} (h : S.regularBase x = S.M.projection z) :
    ∃! y, S.forget y = x ∧ S.pi₁ y = z := by
  obtain ⟨y,rfl⟩ := S.forget_cover.toIsQuotientMap.surjective x
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
    (S.M.covering.apply_eq_iff_mem_orbit.mp h.symm)
  refine ⟨g • y,⟨S.forget_smul g y,(S.pi_smul g y).trans hg⟩,?_⟩
  rintro w ⟨he,hz⟩
  obtain ⟨a,rfl⟩ := S.forget_eq.mp he
  have ha : a = g := IsCancelSMul.right_cancel' a g (S.pi₁ y) (by
    rw [← pi_smul,hz,hg])
  rw [ha]

theorem base_closed : IsClosedMap S.regularBase := by
  intro E hE
  apply S.M.projection_open.isQuotientMap.isCoinducing.isClosed_preimage.mp
  have he : S.M.projection ⁻¹' (S.regularBase '' E) = S.pi₁ '' (S.forget ⁻¹' E) := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,⟨hy,hz⟩,_⟩ := S.mark h
      exact ⟨y,by rw [mem_preimage,hy]; exact hx,hz⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨S.forget y,hy,rfl⟩
  rw [he]
  exact S.pi_proper.isClosedMap _ (hE.preimage S.forget_cover.toIsQuotientMap.continuous)

theorem base_fibre (z : ℍ) :
    S.regularBase ⁻¹' {S.M.projection z} = S.forget '' (S.pi₁ ⁻¹' {z}) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,⟨hy,hz⟩,_⟩ := S.mark h
    exact ⟨y,hz,hy⟩
  · rintro ⟨y,hy,rfl⟩
    exact congrArg S.M.projection (show S.pi₁ y = z from hy)

theorem proper : IsProperMap S.regularBase := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨S.base_continuous,S.base_closed,?_⟩
  intro w
  obtain ⟨z,rfl⟩ := S.M.projection_open.surjective w
  rw [S.base_fibre]
  exact (S.pi_proper.isCompact_preimage isCompact_singleton).image
    S.forget_cover.toIsQuotientMap.continuous

def raw (z : U) (w : ℂ × ℂ) := S.forget (S.point z w)

theorem raw_base (z w) : S.regularBase (S.raw z w) = S.M.projection (halfPlane.symm z) := rfl

theorem raw_surj (x : S.Regular) : ∃ z w, S.raw z w = x := by
  obtain ⟨y,rfl⟩ := S.forget_cover.toIsQuotientMap.surjective x
  obtain ⟨z,w,rfl⟩ := S.point_surj y
  exact ⟨z,w,rfl⟩

theorem raw_eq (z t : U) (w v : ℂ × ℂ) :
    S.raw t v = S.raw z w ↔ ∃ g : Γ, baseMap g.val z = t ∧
      -S.fibreMap g z w + v ∈ lattice t.val S.τ (S.σ t.val) := by
  rw [raw,raw,S.forget_eq]
  apply exists_congr
  intro g
  change S.deck g _ = _ ↔ _
  rw [S.deck_point,S.point_eq]
  exact and_congr_right fun h => by rw [h]


theorem raw_eq_same (z : U) (w v : ℂ × ℂ) :
    S.raw z w = S.raw z v ↔ -w + v ∈ lattice z.val S.τ (S.σ z.val) := by
  rw [raw,raw]
  suffices S.forget (S.point z w) = S.forget (S.point z v) ↔ S.point z w = S.point z v by
    rw [this,S.point_eq,and_iff_right rfl]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := S.forget_eq.mp h
    have he : g = 1 := IsCancelSMul.right_cancel' g 1 (halfPlane.symm z) (by
      rw [← S.pi_point z v,← pi_smul,hg,one_smul,pi_point,pi_point])
    rw [he,one_smul] at hg
    exact hg.symm
  exact congrArg S.forget

theorem raw_smul (g : Γ) (z : U) (w : ℂ × ℂ) :
    S.raw (baseMap g.val z) (S.fibreMap g z w) = S.raw z w := by
  rw [raw,← S.deck_point]
  exact S.forget_smul _ _

end Six

theorem modOne_local {W : Type*} [TopologicalSpace W] :
    IsLocalHomeomorph (Prod.map (id : W → W) modOne) := by
  have ho := IsOpenQuotientMap.id.prodMap (f := (id : W → W)) modOne_quotient
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  choose V hv hx hi using fun i => (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isLocallyInjective (x.2 i)
  let D : Set (W × (Fin 4 → ℝ)) := ⋂ i, {y | y.2 i ∈ V i}
  have hd : IsOpen D := isOpen_iInter_of_finite fun i =>
    (hv i).preimage ((continuous_apply i).comp continuous_snd)
  refine ⟨D,hd.mem_nhds (mem_iInter.mpr hx),?_⟩
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ho.continuous.comp continuous_subtype_val) _ (ho.isOpenMap.comp hd.isOpenMap_subtype_val)
  intro p q h
  apply Subtype.ext
  refine Prod.ext (congrArg (@Prod.fst W (UnitAddTorus (Fin 4))) h) ?_
  funext i
  exact hi i (mem_iInter.mp p.property i) (mem_iInter.mp q.property i)
    (congrFun (congrArg (@Prod.snd W (UnitAddTorus (Fin 4))) h) i)

theorem family_local {W : Type*} [TopologicalSpace W] (F : Family W) :
    IsLocalHomeomorph F.project := modOne_local.comp F.coverEquiv.symm.isLocalHomeomorph

namespace Six
variable (S : Six)

theorem point_local : IsLocalHomeomorph (fun p : U × (ℂ × ℂ) => S.point p.1 p.2) :=
  by
    have h : (fun p : U × (ℂ × ℂ) => S.point p.1 p.2) =
        S.family.trivialization.symm ∘ S.family.project :=
      funext fun p => (S.family.trivialization.symm_apply_apply (S.point p.1 p.2)).symm
    rw [h]
    exact S.family.trivialization.symm.isLocalHomeomorph.comp (family_local S.family)

theorem raw_local : IsLocalHomeomorph (fun p : U × (ℂ × ℂ) => S.raw p.1 p.2) :=
  S.forget_cover.isLocalHomeomorph.comp S.point_local

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.forget_cover
#print axioms S3xS3.Analysis.Six.hausdorff
#print axioms S3xS3.Analysis.Six.proper
#print axioms S3xS3.Analysis.Six.raw_eq
#print axioms S3xS3.Analysis.Six.raw_local
