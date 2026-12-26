module
public import Model
public import Transport

/-! Compactness by the seven compact end covers and properness of the regular family. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff Manifold

namespace Six
variable (S : Six)

theorem kept_inv {t : ℂ} (h : ∀ j : Fin 6, t ≠ S.centre (some j)) :
    t ≠ 0 ∧ t⁻¹ ∈ baseSet := by
  have hh (i) : t ≠ Sheet.omitted i := by
    obtain ⟨j,rfl⟩ := S.M.index_surjective i
    exact h j
  refine ⟨hh 0,?_⟩
  change Belyi.D.eval t⁻¹ ≠ 0
  intro he
  obtain ⟨i,hi⟩ := Sheet.poles.surjective ⟨t⁻¹,he⟩
  apply hh i.succ
  change t = (Sheet.poles i).val⁻¹
  rw [hi]
  exact (inv_inv _).symm

theorem compact_kept (W : EndIndex → Set ℂ) (ho : ∀ e, IsOpen (W e))
    (hc : ∀ e, S.centre e ∈ W e) :
    ∃ L : Set S.Model, IsCompact L ∧ ∀ x : S.Regular, S.baseX x ≠ 0 →
      (∀ e, S.readBase e x ∉ W e) → S.embed x ∈ L := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((ho none).mem_nhds (hc none))
  let K := Metric.closedBall (0 : ℂ) r⁻¹ \ ⋃ j : Fin 6, W (some j)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_iUnion fun j => ho _)
  have hm (t : K) : t.val ≠ 0 ∧ t.val⁻¹ ∈ baseSet := by
    apply S.kept_inv
    intro j he
    exact t.property.2 (mem_iUnion.mpr ⟨j,he.symm ▸ hc (some j)⟩)
  let u : K → baseSet := fun t => ⟨t.val⁻¹,(hm t).2⟩
  have hu : Continuous u :=
    (continuous_subtype_val.inv₀ fun t => (hm t).1).subtype_mk _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hL := S.proper.isCompact_preimage (isCompact_range hu)
  refine ⟨_,hL.image_of_continuousOn (f := S.embed) ?_,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := hx
    apply ContinuousAt.continuousWithinAt
    apply S.embed_cont
    change (S.regularBase x).val ≠ 0
    rw [← ht]
    exact inv_ne_zero (hm t).1
  intro x hx hw
  have hl : r ≤ ‖S.baseX x‖ := by
    by_contra! hl
    exact hw none (hb (show S.baseX x ∈ Metric.ball (0 : ℂ) r by simpa using hl))
  have ht : S.baseT x ∈ K := by
    refine ⟨?_,fun hh => ?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,baseT,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr hx) hr]
      exact hl
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact hw (some j) hj
  exact ⟨x,⟨⟨_,ht⟩,Subtype.ext (inv_inv (S.baseX x))⟩,rfl⟩

instance compact : CompactSpace S.Model := by
  choose K hk he using S.compact_end
  have h (e) := mem_nhds_iff.mp (he e)
  choose W hw ho hc using h
  obtain ⟨L,hL,hc'⟩ := S.compact_kept W ho hc
  have hu := hL.union (isCompact_iUnion hk)
  apply isCompact_univ_iff.mp
  suffices L ∪ ⋃ i, K i = univ by rwa [← this]
  apply S.closed_of_cover _ hu.isClosed
  intro x hx
  by_cases ht : ∀ e, S.readBase e x ∉ W e
  · exact Or.inl (hc' x hx ht)
  push Not at ht
  obtain ⟨e,ht⟩ := ht
  exact Or.inr (mem_iUnion.mpr ⟨e,hw e ht x hx rfl⟩)

instance charts : ChartedSpace ComplexModel S.Model := S.glue.atlas.charts
instance manifold : IsManifold S3xS3.I ω S.Model := S.glue.atlas.manifold

theorem volume : HasTrivialCanonicalBundle S.Model := S.glue.atlas.volume

theorem target (d : S.Model ≃ₘ⟮S3xS3.R, S3xS3.P⟯ SphereProduct) : Target :=
  target_of_diffeomorph d S.volume

end Six

/-- No unproved analytic input. The compact manifold is the constructed
filling. Identifying its smooth type remains a separate task. -/
theorem compact_volume_model :
    ∃ S : Six, Nonempty S.Model ∧ CompactSpace S.Model ∧ T2Space S.Model ∧
      SecondCountableTopology S.Model ∧ HasTrivialCanonicalBundle S.Model := by
  obtain ⟨S⟩ := Six.exists_six
  exact ⟨S,S.glue.nonempty,S.compact,S.model_hausdorff,S.model_second_countable,S.volume⟩

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.compact
#print axioms S3xS3.Analysis.Six.volume
#print axioms S3xS3.Analysis.Six.target
#print axioms S3xS3.Analysis.compact_volume_model
