module
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import AlignedSurgery
public import StraightCoordinates
public import Wikipedia.NoExoticSixSphere.PartialDiffeomorphProduct

/-! The native new surgery patch is a genuine open tube germ along the belt. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology

namespace Surgery

open FramedSurgery

def tubeInc : PartialDiffeomorph tubeModel tubeModel beltDomain Tube ∞ :=
  partialDiffeomorphProd
    (openSubsetPartialDiffeomorph (I := 𝓡 4) (openUnitDisk (Vector 4))
      ⟨⟨0,by simp [openUnitDisk]⟩⟩)
    (Diffeomorph.refl (𝓡 2) (Sphere 2) ∞).toPartialDiffeomorph

theorem tubeInc_source (z : beltDomain) : z ∈ tubeInc.source := by
  constructor
  · change z.1 ∈ ((openUnitDisk (Vector 4)).openPartialHomeomorphSubtypeCoe
      ⟨⟨0,by simp [openUnitDisk]⟩⟩).source
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
    trivial
  · exact mem_univ _

def diskCenter (s : Sphere 2) : beltDomain := (⟨0,by simp [openUnitDisk]⟩,s)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Vector 6) M] [T2Space M]
  {A : Face M}

theorem actual_belt (d : SmoothBoundaryData (E := Vector 4) A 2) :
    let _ := d.charted
    ∃ f : Tube → Result A,
      (∀ z : beltDomain, f (z.1.val,z.2) = newMap (E := Vector 4) A 2 z) ∧
      Injective (f ∘ center) ∧
      ∀ s, IsLocalDiffeomorphAt tubeModel (𝓡 6) ∞ f (center s) := by
  let _ := d.charted
  let Φ := tubeInc.symm.trans d.newPartial
  have he (z : beltDomain) : Φ (z.1.val,z.2) = newMap (E := Vector 4) A 2 z := by
    have h : tubeInc.symm (z.1.val,z.2) = z := tubeInc.left_inv (tubeInc_source z)
    exact (congrArg d.newPartial h).trans (d.new_point _)
  refine ⟨Φ,he,?_,?_⟩
  · have h : (Φ : Tube → Result A) ∘ center = onBelt A := funext fun s ↦ he (diskCenter s)
    rw [h]
    exact (beltMap_isClosedEmbedding (E := Vector 4) A 2).injective
  · intro s
    apply Φ.isLocalDiffeomorphAt
    refine ⟨tubeInc.map_source (tubeInc_source (diskCenter s)),?_⟩
    change tubeInc.symm (center s) ∈ d.newPartial.source
    rw [d.new_source]
    trivial

theorem align_of_belt (d : SmoothBoundaryData (E := Vector 4) A 2) :
    let _ := d.charted
    ∀ (D : Result A ≃ₘ⟮𝓡 6,𝓡 6⟯ Sphere 6) (L : Split),
      (∀ s, D (onBelt A s) = L.belt s) → Nonempty (Aligned A) := by
  let _ := d.charted
  dsimp only
  intro D L h
  obtain ⟨f,he,_,hl⟩ := actual_belt d
  have hloc (s) := (hl s).comp (𝓡 6) (Sphere 6) (D.isLocalDiffeomorph _)
  have heq (s) : (D ∘ f) (center s) = L.belt s :=
    (congrArg D (he (diskCenter s))).trans (h s)
  obtain ⟨L',E,r,hr,hE⟩ := straighten_coordinates L (D ∘ f) hloc heq
  refine ⟨⟨d,L',D.trans E,r,hr,fun z hz ↦ ?_⟩⟩
  exact (congrArg (D.trans E) (he z).symm).trans (hE (z.1.val,z.2) hz)

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.actual_belt
#print axioms S3xS3.Analysis.Surgery.align_of_belt
