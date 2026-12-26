module
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import InternalNormal
public import Wikipedia.NoExoticSixSphere.InjectiveLocalDiffeomorph
public import Wikipedia.SmoothSixDPoincare.FramedFaceNormalCoordinates

/-! Pass from the internal frame to a full closed attaching face.
Uses the radius restriction of DegreeCollapseEmbeddedSphereFace in lean-proofs,
613af5fc94f43562c18d4e9ae8936beebaaf1b29, with the internal frame constructed
only along the sphere. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open NoExoticSixSphere.EuclideanEmbedding
open Wikipedia.SmoothSixDPoincare
open Metric Topology

namespace Surgery
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Vector 6) M]
  [IsManifold (𝓡 6) ∞ M] [T2Space M]

scoped instance rankFour : Fact (Module.finrank ℝ (Vector 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

scoped instance rankThree : Fact (Module.finrank ℝ (Vector 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

abbrev Face (M : Type) [TopologicalSpace M] [ChartedSpace (Vector 6) M] :=
  SmoothClosedFace (𝓡 3) (𝓡 6) (Sphere 3) (Vector 3) M

abbrev core (A : Face M) := FramedSurgery.coreMap (E := Vector 4) A

omit [IsManifold (𝓡 6) ∞ M] in
theorem close_face
    (ψ : PartialDiffeomorph ((𝓡 3).prod (𝓡 3)) (𝓡 6) (Sphere 3 × Vector 3) M ∞)
    (hψ : univ ×ˢ closedBall (0 : Vector 3) 1 ⊆ ψ.source) :
    ∃ A : Face M, ∀ s, core A s = ψ (s,0) := by
  let j : Sphere 3 × MorseHandle.UnitDisk (Vector 3) → Sphere 3 × Vector 3 :=
    fun p ↦ (p.1,p.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hs (p) : j p ∈ ψ.source := hψ ⟨mem_univ _,p.2.property⟩
  have hc : Continuous (ψ ∘ j) := ψ.contMDiffOn_toFun.continuousOn.comp_continuous hj hs
  have hi : Injective (ψ ∘ j) := by
    intro p q h
    have he : j p = j q := ψ.toPartialEquiv.injOn (hs p) (hs q) h
    exact Prod.ext (congrArg (fun x : Sphere 3 × Vector 3 ↦ x.1) he)
      (Subtype.ext (congrArg (fun x : Sphere 3 × Vector 3 ↦ x.2) he))
  exact ⟨⟨⟨_,hc⟩,hc.isClosedEmbedding hi,ψ,hψ,fun _ _ ↦ rfl⟩,fun _ ↦ rfl⟩

theorem framed_face [CompactSpace M] [Nonempty M] (f : C(Sphere 3,M))
    (hf : ContMDiff (𝓡 3) (𝓡 6) ∞ f) (hi : Injective f)
    (hd : ∀ s, Injective (mfderiv (𝓡 3) (𝓡 6) f s)) :
    ∃ A : Face M, core A = f := by
  obtain ⟨e⟩ := embedding (M := M)
  obtain ⟨r⟩ := retraction e
  obtain ⟨C,hC,hiC,hr⟩ := internal_frame e f hf hi hd
  obtain ⟨ε,hε,he,hl⟩ := e.exists_embedded_internalSphereTube f C r hf hi hC hd hiC hr
  let T := e.internalSphereTube f C r
  let U : Set (Sphere 3 × Vector 3) := univ ×ˢ ball 0 ε
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have ht : IsLocalDiffeomorphOn ((𝓡 3).prod (𝓡 3)) (𝓡 6) ∞ T U :=
    fun p ↦ (hl p.val.1 p.val.2 (ball_subset_closedBall p.property.2)).2
  have hiT : InjOn T U := by
    intro p hp q hq heq
    let j (p : Sphere 3 × closedBall (0 : Vector 3) ε) := (p.1,p.2.val)
    exact congrArg j (he.injective (a₁ := (p.1,⟨p.2,ball_subset_closedBall hp.2⟩))
      (a₂ := (q.1,⟨q.2,ball_subset_closedBall hq.2⟩)) heq)
  let Φ := injectiveLocalPartialDiffeomorph hU hiT ht
  let L : Vector 3 ≃L[ℝ] Vector 3 :=
    (LinearEquiv.smulOfNeZero ℝ (Vector 3) (ε/2) (half_pos hε).ne').toContinuousLinearEquiv
  let D := (Diffeomorph.refl (𝓡 3) (Sphere 3) ∞).prodCongr L.toDiffeomorph
  have hs : univ ×ˢ closedBall (0 : Vector 3) 1 ⊆
      (D.toPartialDiffeomorph.trans Φ).source := by
    intro p hp
    refine ⟨mem_univ _,mem_univ _,?_⟩
    change (ε/2) • p.2 ∈ ball (0 : Vector 3) ε
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    nlinarith [mem_closedBall_zero_iff.mp hp.2]
  obtain ⟨A,ha⟩ := close_face _ hs
  refine ⟨A,ContinuousMap.ext fun s ↦ ?_⟩
  rw [ha]
  change e.internalSphereTube f C r (s,L 0) = f s
  rw [map_zero,e.internalSphereTube_core]

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.close_face
#print axioms S3xS3.Analysis.Surgery.framed_face
