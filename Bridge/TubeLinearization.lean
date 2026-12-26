module
public import TubeGerm

/-! Interpolate a tube germ to its normal derivative through regular germs along the whole axis. -/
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

namespace Fixed
variable {f : Tube → Tube} (hf : Fixed f)

def blend (f : Tube → Tube) (q : ℝ × Tube) : Vector 3 :=
  (f q.2).2.val + q.1 • (q.2.2.val - (f q.2).2.val)

def path (f : Tube → Tube) (q : ℝ × Tube) : Tube :=
  ((f q.2).1 + q.1 • (derivative f q.2.2 q.2.1 - (f q.2).1),ray (blend f q))

theorem path_zero (z : Tube) : path f (0,z) = f z := by
  simp [path,blend]

theorem path_one (z : Tube) : path f (1,z) = fiber (derivative f) z := by
  simp [path,blend,fiber]

include hf

theorem path_fixed (t : ℝ) (s : Sphere 2) : path f (t,center s) = center s := by
  simp only [path,blend,hf.fix]
  simp [center]

theorem path_derivative (t : ℝ) (s : Sphere 2) :
    derivative (fun z ↦ path f (t,z)) s = derivative f s := by
  let g := fun v : Vector 4 ↦ (f (v,s)).1
  have h : ContMDiffAt (𝓡 4) (𝓡 4) ∞ g 0 := by
    have hu : ContMDiffAt (𝓡 4) tubeModel ∞ (fun v : Vector 4 ↦ (v,s)) 0 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact ((hf.regular s).contMDiffAt.comp (0 : Vector 4) hu).fst
  have hd : HasFDerivAt g (derivative f s) 0 :=
    (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h' := hd.add (((derivative f s).hasFDerivAt.sub hd).const_smul t)
  simp only [sub_self,smul_zero,add_zero] at h'
  exact h'.fderiv

theorem path_smooth (t : ℝ) (s : Sphere 2) :
    ∀ᶠ q in 𝓝 (t,center s), ContMDiffAt timeTube tubeModel ∞ (path f) q := by
  have ht : ContMDiff timeTube 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × Tube → ℝ) := contMDiff_fst
  have hz : ContMDiff timeTube tubeModel ∞ (Prod.snd : ℝ × Tube → Tube) := contMDiff_snd
  have hd : ContMDiff timeTube (𝓡 4) ∞
      (fun q : ℝ × Tube ↦ derivative f q.2.2 q.2.1) :=
    (hf.smooth_derivative.comp hz.snd).clm_apply hz.fst
  have h : ∀ᶠ q in 𝓝 (t,center s), ContMDiffAt timeTube tubeModel ∞ (f ∘ Prod.snd) q :=
    ((hz (t,center s)).continuousAt.eventually (hf.smooth_near s)).mono
      (fun q hq ↦ hq.comp q (hz q))
  have hb : ∀ᶠ q in 𝓝 (t,center s), ContMDiffAt timeTube (𝓡 3) ∞ (blend f) q := by
    have h₁ : ContMDiff timeTube (𝓡 3) ∞ (fun q : ℝ × Tube ↦ q.2.2.val) :=
      contMDiff_coe_sphere.comp hz.snd
    filter_upwards [h] with q hq
    have h₂ : ContMDiffAt timeTube (𝓡 3) ∞ (fun q : ℝ × Tube ↦ (f q.2).2.val) q :=
      contMDiff_coe_sphere.contMDiffAt.comp q hq.snd
    exact h₂.add ((ht q).smul ((h₁ q).sub h₂))
  have hn : blend f (t,center s) ≠ 0 := by
    simpa only [blend,hf.fix,sub_self,smul_zero,add_zero] using ne_zero_of_mem_unit_sphere s
  filter_upwards [h,hb,hb.self_of_nhds.continuousAt.eventually (isOpen_ne.mem_nhds hn)]
    with q hq hq' hne
  exact (hq.fst.add ((ht q).smul ((hd q).sub hq.fst))).prodMk ((ray_smooth hne).comp q hq')

theorem straighten (L : Split) : ∃ L' : Split, Related (𝓡 6) axis (L.tube ∘ f) L'.tube := by
  have h := deform_tube L hf.path_fixed hf.path_smooth (fun t s ↦ by
    rw [hf.path_derivative]
    exact hf.injective_derivative s)
  have h₀ : (fun z ↦ L.tube (path f (0,z))) = L.tube ∘ f :=
    funext fun z ↦ congrArg L.tube (path_zero z)
  have h₁ : (fun z ↦ L.tube (path f (1,z))) = L.tube ∘ fiber (derivative f) :=
    funext fun z ↦ congrArg L.tube (path_one z)
  rw [h₀,h₁] at h
  obtain ⟨L',he⟩ := remove_frame L _ hf.smooth_derivative hf.injective_derivative
  exact ⟨L',h.trans he⟩

end Fixed
end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.Fixed.path_fixed
#print axioms S3xS3.Analysis.Surgery.Fixed.path_derivative
#print axioms S3xS3.Analysis.Surgery.Fixed.path_smooth
#print axioms S3xS3.Analysis.Surgery.Fixed.straighten
