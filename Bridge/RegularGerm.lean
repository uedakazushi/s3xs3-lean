module
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Wikipedia.NoExoticSixSphere.ManifoldLocalInverse
public import Wikipedia.NoExoticSixSphere.OpenSubsetSmoothMaps
public import Wikipedia.NoExoticSixSphere.OpenSubsetDifferential
public import Wikipedia.SmoothSixDPoincare.CompactLocalDiffeomorph

/-! Local inverse functions with smoothness only on a neighborhood. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open Wikipedia.SmoothSixDPoincare NoExoticSixSphere
namespace Germ
variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
variable {F G Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace Y] [ChartedSpace G Y]

theorem of_injective [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ Y]
    {f : X → Y} {x : X} (h : ∀ᶠ z in 𝓝 x, ContMDiffAt I J ∞ f z)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hi : Injective (mfderiv I J f x)) : IsLocalDiffeomorphAt I J ∞ f x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h
  let U : Opens X := ⟨s,ho⟩
  let u : U := ⟨x,hx⟩
  have hf : ContMDiff I J ∞ (fun z : U ↦ f z.val) :=
    (contMDiffOn_iff_openSubset U f).mp (fun _ hz ↦ (hs hz).contMDiffWithinAt)
  have hsur : Surjective (mfderiv I J f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  have hreg : Surjective (mfderiv I J (f ∘ (Subtype.val : U → X)) u) := by
    rw [mfderiv_comp u (h.self_of_nhds.mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_openSubset_val (I := I) U u).mdifferentiableAt (by simp))]
    exact hsur.comp (mfderiv_openSubset_val_bijective (I := I) U u).surjective
  obtain ⟨Φ,hΦ,he⟩ := isLocalDiffeomorphAt_of_surjective_mfderiv hf hd u hreg
  let ι := openSubsetPartialDiffeomorph (I := I) U ⟨u⟩
  have hu : u ∈ ι.source := by
    change u ∈ (U.openPartialHomeomorphSubtypeCoe ⟨u⟩).source
    rw [Opens.openPartialHomeomorphSubtypeCoe_source]
    exact mem_univ _
  refine ⟨ι.symm.trans Φ, ⟨ι.map_source hu,?_⟩,?_⟩
  · change ι.symm (ι u) ∈ Φ.source
    exact (ι.left_inv hu).symm ▸ hΦ
  · intro z hz
    exact (congrArg f (ι.right_inv hz.1)).symm.trans (he hz.2)


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem block (D : V × E →L[ℝ] V × E) (hD : ∀ w, D (0,w) = (0,w)) :
    Injective D ↔ Injective (fun v ↦ (D (v,0)).1) := by
  have he (v : V) (w : E) : D (v,w) = ((D (v,0)).1,(D (v,0)).2+w) := by
    have h : (v,w) = (v,0) + (0,w) := by simp
    rw [h,map_add,hD]
    exact Prod.ext (add_zero _) rfl
  constructor
  · intro hi v w h
    have H : D (v,-(D (v,0)).2) = D (w,-(D (w,0)).2) := by
      rw [he v (-(D (v,0)).2),he w (-(D (w,0)).2),add_neg_cancel,add_neg_cancel]
      exact Prod.ext h rfl
    exact congrArg Prod.fst (hi H)
  · rintro hi ⟨v,y⟩ ⟨w,z⟩ h
    rw [he v y,he w z] at h
    have heq := congrArg Prod.fst h
    have hv : v = w := hi heq
    subst w
    have h' := congrArg Prod.snd h
    exact Prod.ext rfl (add_left_cancel h')

def normal (f : V × X → V × X) (s : V) (x : X) : V →L[ℝ] V :=
  fderiv ℝ (fun v ↦ (f (v,x)).1) s

theorem normal_iff {f : V × X → V × X} {s : V} {x : X}
    (hf : MDifferentiableAt ((𝓘(ℝ,V)).prod I) ((𝓘(ℝ,V)).prod I) f (s,x))
    (hfix : ∀ y, f (s,y) = (s,y)) :
    Injective (mfderiv ((𝓘(ℝ,V)).prod I) ((𝓘(ℝ,V)).prod I) f (s,x)) ↔
      Injective (normal f s x) := by
  let J := (𝓘(ℝ,V)).prod I
  let D : V × E →L[ℝ] V × E := mfderiv J J f (s,x)
  have hD (w : E) : D (0,w) = (0,w) := by
    have he : f ∘ (fun y ↦ (s,y)) = (fun y ↦ (s,y)) := funext hfix
    have hm : MDifferentiableAt I J (fun y ↦ (s,y)) x :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := mfderiv_comp x hf hm
    rw [he,mfderiv_prod_right] at h
    exact (DFunLike.congr_fun h w).symm
  rw [show Injective (mfderiv J J f (s,x)) ↔ _ from block D hD]
  have he : (fun v ↦ (D (v,0)).1) = normal f s x := by
    have hm : MDifferentiableAt 𝓘(ℝ,V) J (fun v ↦ (v,x)) s :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hp : MDifferentiableAt J 𝓘(ℝ,V) Prod.fst (f (s,x)) := mdifferentiableAt_fst
    have h := mfderiv_comp s (hp.comp _ hf) hm
    rw [mfderiv_comp _ hp hf,mfderiv_prod_left,mfderiv_fst] at h
    rw [mfderiv_eq_fderiv] at h
    exact congrArg DFunLike.coe h.symm
  rw [he]


variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X]
  [FiniteDimensional ℝ V]

theorem local_normal {f : V × X → V × X} {s : V} {x : X}
    (hf : ∀ᶠ z in 𝓝 (s,x), ContMDiffAt ((𝓘(ℝ,V)).prod I) ((𝓘(ℝ,V)).prod I) ∞ f z)
    (hfix : ∀ y, f (s,y) = (s,y)) (hi : Injective (normal f s x)) :
    IsLocalDiffeomorphAt ((𝓘(ℝ,V)).prod I) ((𝓘(ℝ,V)).prod I) ∞ f (s,x) :=
  of_injective hf rfl ((normal_iff (hf.self_of_nhds.mdifferentiableAt (by simp)) hfix).mpr hi)

theorem lift_local {f : ℝ × X → X} {s : ℝ} {x : X}
    (hf : ∀ᶠ z in 𝓝 (s,x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) I ∞ f z)
    (hfix : ∀ y, f (s,y) = y) :
    IsLocalDiffeomorphAt ((𝓘(ℝ,ℝ)).prod I) ((𝓘(ℝ,ℝ)).prod I) ∞
      (fun z ↦ (z.1,f z)) (s,x) := by
  refine local_normal (hf.mono fun _ hz ↦ contMDiffAt_fst.prodMk hz)
    (fun y ↦ Prod.ext rfl (hfix y)) ?_
  change Injective (fderiv ℝ (@id ℝ) s)
  rw [fderiv_id]
  exact injective_id

end Germ

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Germ.of_injective
#print axioms S3xS3.Analysis.Germ.normal_iff
#print axioms S3xS3.Analysis.Germ.local_normal
#print axioms S3xS3.Analysis.Germ.lift_local
