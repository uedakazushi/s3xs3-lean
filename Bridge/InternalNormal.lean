module
public import Wikipedia.NoExoticSixSphere.CompactTubularRetraction
public import Wikipedia.NoExoticSixSphere.SphereInternalNormalFrame
public import Wikipedia.NoExoticSixSphere.EmbeddedInternalSphereTube

/-! A tubular retraction and an internal three-frame without a normal frame on the ambient manifold. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open NoExoticSixSphere.EuclideanEmbedding

namespace Surgery
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Vector 6) M]
  [IsManifold (𝓡 6) ∞ M] [T2Space M]

theorem embedding [CompactSpace M] : Nonempty (EuclideanEmbedding 6 M) := by
  obtain ⟨N,e,he,hc,hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 6) (M := M)
  exact ⟨⟨N,e,he,hc,hd⟩⟩

omit [T2Space M] in
theorem retraction [CompactSpace M] [Nonempty M] (e : EuclideanEmbedding 6 M) :
    Nonempty (TubularRetraction e) := by
  obtain ⟨r⟩ := e.nonempty_retractionNear isCompact_univ
  exact ⟨{
    domain := r.domain
    toFun := r.toFun
    smooth := r.smooth
    fixes := fun x ↦ r.fixes x (r.covers (mem_univ _))
    contains := by
      rintro _ ⟨x,rfl⟩
      exact r.contains ⟨x,r.covers (mem_univ _),rfl⟩
    submersive := r.submersive }⟩

theorem subtract_projection {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {L K : Submodule ℝ F} (h : L ≤ K) :
    (K ⊓ Lᗮ).starProjection = K.starProjection - L.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  rw [_root_.sub_apply]
  have hL : L.starProjection x ∈ L := (L.orthogonalProjectionOnto x).property
  have hK : K.starProjection x ∈ K := (K.orthogonalProjectionOnto x).property
  have hx := K.sub_starProjection_mem_orthogonal x
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨K.sub_mem hK (h hL),?_⟩ ?_
  · rw [show K.starProjection x - L.starProjection x =
        (x - L.starProjection x) - (x - K.starProjection x) by abel]
    exact Lᗮ.sub_mem (L.sub_starProjection_mem_orthogonal x) (Submodule.orthogonal_le h hx)
  · rw [← sub_add]
    exact Submodule.add_mem _ (Submodule.orthogonal_le inf_le_left hx)
      (Submodule.orthogonal_le inf_le_right (by rw [Submodule.orthogonal_orthogonal]; exact hL))

variable (e : EuclideanEmbedding 6 M) (f : Sphere 3 → M)
  (hf : ContMDiff (𝓡 3) (𝓡 6) ∞ f) (hi : Injective f)
  (hd : ∀ s, Injective (mfderiv (𝓡 3) (𝓡 6) f s))

omit [T2Space M] [IsManifold (𝓡 6) ∞ M] in
abbrev sphereEmbedding (hf : ContMDiff (𝓡 3) (𝓡 6) ∞ f) (hi : Injective f)
    (hd : ∀ s, Injective (mfderiv (𝓡 3) (𝓡 6) f s)) :
    EuclideanEmbedding 3 (Sphere 3) where
  ambientDimension := e.ambientDimension
  toFun := e.toFun ∘ f
  smooth := e.smooth.comp hf
  closedEmbedding := (e.smooth.continuous.comp hf.continuous).isClosedEmbedding
    (e.closedEmbedding.injective.comp hi)
  injective_mfderiv s := by
    rw [mfderiv_comp s (e.smooth.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    exact (e.injective_mfderiv _).comp (hd s)

include hf hi hd

omit [T2Space M] [IsManifold (𝓡 6) ∞ M] in
theorem nested (s : Sphere 3) :
    (sphereEmbedding e f hf hi hd).tangentImage s ≤ e.tangentImage (f s) := by
  change (mfderiv (𝓡 3) (𝓡 e.ambientDimension) (e.toFun ∘ f) s).range ≤
    (mfderiv (𝓡 6) (𝓡 e.ambientDimension) e.toFun (f s)).range
  rw [mfderiv_comp s (e.smooth.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact LinearMap.range_comp_le_range _ _

omit [T2Space M] in
theorem internal_normal_smooth :
    ContMDiff (𝓡 3) 𝓘(ℝ, Vector e.ambientDimension →L[ℝ] Vector e.ambientDimension) ∞
      (e.internalSphereNormalProjection f) := by
  let g := sphereEmbedding e f hf hi hd
  have he : e.internalSphereNormalProjection f =
      fun s ↦ e.tangentProjection (f s) - g.tangentProjection s :=
    funext fun s ↦ subtract_projection (nested e f hf hi hd s)
  rw [he]
  exact (e.contMDiff_tangentProjection.comp hf).sub g.contMDiff_tangentProjection

omit [T2Space M] [IsManifold (𝓡 6) ∞ M] in
theorem internal_normal_rank (s : Sphere 3) :
    Module.finrank ℝ (e.internalSphereNormalProjection f s).range = 3 := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal (nested e f hf hi hd s)
  rw [finrank_tangentImage,inf_comm] at h
  rw [range_internalSphereNormalProjection]
  exact Nat.add_left_cancel (show 3 + Module.finrank ℝ (e.sphereNormalSpace f s) = 3+3 from
    h.trans (e.finrank_tangentImage (f s)))

omit [T2Space M] in
theorem internal_frame :
    ∃ C : Sphere 3 → Vector 3 →L[ℝ] Vector e.ambientDimension,
      ContMDiff (𝓡 3) 𝓘(ℝ, Vector 3 →L[ℝ] Vector e.ambientDimension) ∞ C ∧
      (∀ s, Injective (C s)) ∧ ∀ s, (C s).range = e.sphereNormalSpace f s := by
  obtain ⟨b⟩ := SphereThreeProjection.nonempty_smoothFrame
    (e.internalSphereNormalProjection f) (e.idempotent_internalSphereNormalProjection f)
    (internal_normal_smooth e f hf hi hd) (internal_normal_rank e f hf hi hd)
  exact ⟨fun s ↦ (b.orthonormal s).val,b.contMDiff_orthonormal,
    fun s ↦ Stiefel.injective (b.orthonormal s),
    fun s ↦ (b.orthonormal_range s).trans (e.range_internalSphereNormalProjection f s)⟩

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.embedding
#print axioms S3xS3.Analysis.Surgery.retraction
#print axioms S3xS3.Analysis.Surgery.subtract_projection
#print axioms S3xS3.Analysis.Surgery.internal_normal_smooth
#print axioms S3xS3.Analysis.Surgery.internal_frame
