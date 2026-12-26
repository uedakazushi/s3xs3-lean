module
public import TubeLinearization

/-! Turn pointwise agreement on the belt into exact agreement on a uniform open tube. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology

open S3xS3.Analysis.Germ
namespace Surgery

theorem axis_radius {P : Tube → Prop} (h : ∀ s, ∀ᶠ q in 𝓝 (center s), P q) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Tube, ‖q.1‖ < r → P q := by
  let U := interior {q | P q}
  have hsub : ({0} : Set (Vector 4)) ×ˢ (univ : Set (Sphere 2)) ⊆ U := by
    rintro ⟨v,s⟩ hv
    have he : v = 0 := hv.1
    subst v
    exact mem_interior_iff_mem_nhds.mpr (h s)
  obtain ⟨V,W,hV,_,h₀,hW,hU⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hsub
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 (h₀ rfl)
  exact ⟨r,hr,fun q hq ↦ interior_subset (hU ⟨hrV (mem_ball_zero_iff.mpr hq),
    hW (mem_univ _)⟩)⟩

theorem straighten_coordinates (L : Split) (f : Tube → Sphere 6)
    (h : ∀ s, IsLocalDiffeomorphAt tubeModel (𝓡 6) ∞ f (center s))
    (he : ∀ s, f (center s) = L.belt s) :
    ∃ (L' : Split) (D : Sphere 6 ≃ₘ⟮𝓡 6, 𝓡 6⟯ Sphere 6) (r : ℝ),
      0 < r ∧ ∀ q : Tube, ‖q.1‖ < r → D (f q) = L'.tube q := by
  let g := Radial.read L ∘ f
  have hm (s : Sphere 2) : f (center s) ∈ Radial.region L := by
    rw [he]
    exact Radial.mem L (center s)
  have hf : Fixed g := by
    constructor
    · intro s
      unfold g
      rw [comp_apply,he]
      exact Radial.read_place L _
    · intro s
      exact (h s).comp tubeModel Tube
        ((Radial.patch L).symm.isLocalDiffeomorphAt _ _ _ (hm s))
  have hfg : Related (𝓡 6) axis f (L.tube ∘ g) := by
    apply Related.of_eq
    rintro _ ⟨s,rfl⟩
    filter_upwards [(h s).contMDiffAt.continuousAt.eventually
      ((Radial.region_open L).mem_nhds (hm s))] with q hq
    exact (Radial.place_read L hq).symm
  obtain ⟨L',hL⟩ := hf.straighten L
  obtain ⟨D,hD⟩ := hfg.trans hL
  obtain ⟨r,hr,heq⟩ := axis_radius (P := fun q ↦ D (f q) = L'.tube q)
    (fun s ↦ hD _ ⟨s,rfl⟩)
  exact ⟨L',D,r,hr,heq⟩

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.axis_radius
#print axioms S3xS3.Analysis.Surgery.straighten_coordinates
