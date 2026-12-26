module
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import BeltFrame
public import AmbientGerm
public import Wikipedia.NoExoticSixSphere.ManifoldParameterFDeriv

/-! Transport normal frame deformations to diffeomorphisms of the ambient six-sphere. -/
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

abbrev center (s : Sphere 2) : Tube := (0,s)
def axis := range center

theorem axis_compact : IsCompact axis := isCompact_range (continuous_const.prodMk continuous_id)

theorem tube_local (L : Split) (z : Tube) :
    IsLocalDiffeomorphAt tubeModel (𝓡 6) ∞ L.tube z :=
  (Radial.patch L).isLocalDiffeomorphAt _ _ _ (mem_univ z)

structure Fixed (f : Tube → Tube) : Prop where
  fix : ∀ s, f (center s) = center s
  regular : ∀ s, IsLocalDiffeomorphAt tubeModel tubeModel ∞ f (center s)

abbrev derivative (f : Tube → Tube) := normal f (0 : Vector 4)

namespace Fixed
variable {f : Tube → Tube} (h : Fixed f)

include h

theorem smooth_near (s : Sphere 2) :
    ∀ᶠ z in 𝓝 (center s), ContMDiffAt tubeModel tubeModel ∞ f z := by
  obtain ⟨Φ,hΦ,he⟩ := h.regular s
  filter_upwards [Φ.open_source.mem_nhds hΦ] with z hz
  exact (show IsLocalDiffeomorphAt tubeModel tubeModel ∞ f z from ⟨Φ,hz,he⟩).contMDiffAt

theorem smooth_derivative : ContMDiff (𝓡 2) 𝓘(ℝ,Operator) ∞ (derivative f) := by
  intro s
  have hswap : ContMDiffAt ((𝓡 2).prod (𝓡 4)) tubeModel ∞
      (fun a : Sphere 2 × Vector 4 ↦ (a.2,a.1)) (s,0) :=
    contMDiffAt_snd.prodMk contMDiffAt_fst
  exact NoExoticSixSphere.ContMDiffAt.fderiv_parameter
    (F := fun t u ↦ (f (u,t)).1) (g := fun _ ↦ (0 : Vector 4))
    ((h.regular s).contMDiffAt.comp (s,0) hswap).fst contMDiffAt_const

theorem injective_derivative (s : Sphere 2) : Injective (derivative f s) :=
  (normal_iff ((h.regular s).mdifferentiableAt (by simp)) h.fix).mp
    ((h.regular s).mfderivToContinuousLinearEquiv (by simp)).injective

end Fixed

abbrev timeTube := (𝓘(ℝ,ℝ)).prod tubeModel

theorem deform_tube (L : Split) {p : ℝ × Tube → Tube}
    (hfix : ∀ t s, p (t,center s) = center s)
    (hs : ∀ t s, ∀ᶠ z in 𝓝 (t,center s), ContMDiffAt timeTube tubeModel ∞ p z)
    (hi : ∀ t s, Injective (derivative (fun z ↦ p (t,z)) s)) :
    Related (𝓡 6) axis (fun x ↦ L.tube (p (0,x))) (fun x ↦ L.tube (p (1,x))) := by
  apply deform (I := tubeModel) (p := L.tube ∘ p) axis_compact
  · rintro t _ _ ⟨s,rfl⟩
    filter_upwards [hs t s] with z hz
    exact (Radial.smooth_place L _).comp z hz
  · rintro t _ _ ⟨s,rfl⟩ _ ⟨u,rfl⟩ he
    simp only [comp_apply,hfix] at he
    exact (Radial.read_place L _).symm.trans
      ((congrArg (Radial.read L) he).trans (Radial.read_place L _))
  · rintro t _ _ ⟨s,rfl⟩
    have ht : ContMDiff tubeModel timeTube ∞ (fun z : Tube ↦ (t,z)) :=
      contMDiff_const.prodMk contMDiff_id
    have h : ∀ᶠ z in 𝓝 (center s), ContMDiffAt tubeModel tubeModel ∞
        (fun x ↦ p (t,x)) z := by
      filter_upwards [(ht (center s)).continuousAt.eventually (hs t s)] with z hz
      exact hz.comp z (ht z)
    exact (local_normal h (hfix t) (hi t s)).comp (𝓡 6) (Sphere 6) (tube_local L _)


def fiber (A : Sphere 2 → Operator) (z : Tube) : Tube := (A z.2 z.1,z.2)

def Split.twist (L : Split) (e : Aut) : Split :=
  (e.prodCongr (ContinuousLinearEquiv.refl ℝ (Vector 3))).trans L

theorem remove_frame (L : Split) (A : Sphere 2 → Operator)
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,Operator) ∞ A) (hi : ∀ s, Injective (A s)) :
    ∃ L' : Split, Related (𝓡 6) axis (L.tube ∘ fiber A) L'.tube := by
  obtain ⟨H,e,hH,hI,h₀,h₁⟩ := frame_path A hs hi
  let p := fun q : ℝ × Tube ↦ (H (q.1,q.2.2) q.2.1,q.2.2)
  have hp : ContMDiff timeTube tubeModel ∞ p := by
    have ha : ContMDiff timeTube 𝓘(ℝ,Operator) ∞ (fun q : ℝ × Tube ↦ H (q.1,q.2.2)) :=
      hH.comp (contMDiff_fst.prodMk contMDiff_snd.snd)
    exact (ha.clm_apply contMDiff_snd.fst).prodMk contMDiff_snd.snd
  have hfix (t : ℝ) (s : Sphere 2) : p (t,center s) = center s :=
    Prod.ext (map_zero (H (t,s))) rfl
  have hinj (t : ℝ) (s : Sphere 2) : Injective (derivative (fun z ↦ p (t,z)) s) := by
    change Injective (fderiv ℝ (H (t,s)) (0 : Vector 4))
    rw [(H (t,s)).fderiv]
    exact hI _
  have hr := deform_tube L hfix (fun _ _ ↦ Eventually.of_forall hp) hinj
  have he₀ : (fun x ↦ L.tube (p (0,x))) = L.tube ∘ fiber A := by
    funext x
    simp only [p,h₀,fiber,comp_apply]
  have he₁ : (fun x ↦ L.tube (p (1,x))) = (L.twist e).tube := by
    funext x
    simp only [p,h₁]
    rfl
  rw [he₀,he₁] at hr
  exact ⟨_,hr⟩

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.Fixed.smooth_derivative
#print axioms S3xS3.Analysis.Surgery.Fixed.injective_derivative
#print axioms S3xS3.Analysis.Surgery.deform_tube
#print axioms S3xS3.Analysis.Surgery.remove_frame
