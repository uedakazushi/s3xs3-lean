module
public import RadialPatch

/-! Two charts of the second three-sphere with the inversion transition used by surgery. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open NoExoticSixSphere.SphereRadialRetraction
open Metric Topology

namespace Surgery

namespace Stereo
open scoped RealInnerProductSpace

abbrev pole := spherePole 3

def outer (v : Vector 3) : Sphere 3 := (sphereProjection 3).symm ((2 : ℝ) • v)
def innerChart (v : Vector 3) : Sphere 3 := -outer (-v)
def project (t : Sphere 3) : Vector 3 := (2 : ℝ)⁻¹ • sphereProjection 3 t
def projectInner (t : Sphere 3) : Vector 3 := -project (-t)

theorem outer_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ outer := by
  have h := (sphereProjectionDiffeomorph 3).contMDiffOn_invFun
  change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sphereProjection 3).symm (sphereProjection 3).target at h
  rw [sphereProjection_target,contMDiffOn_univ] at h
  have hs : ContDiff ℝ ∞ (fun v : Vector 3 ↦ (2:ℝ) • v) := by fun_prop
  exact h.comp hs.contMDiff

theorem inner_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ innerChart :=
  contMDiff_neg_sphere.comp (outer_smooth.comp contMDiff_id.neg)

theorem project_smooth {t : Sphere 3} (ht : t ≠ pole) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ project t := by
  have h := (sphereProjectionDiffeomorph 3).contMDiffOn_toFun
  change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sphereProjection 3) (sphereProjection 3).source at h
  rw [sphereProjection_source] at h
  have hs : ContDiff ℝ ∞ (fun v : Vector 3 ↦ (2:ℝ)⁻¹ • v) := by fun_prop
  exact hs.contMDiff.contMDiffAt.comp t
    (h.contMDiffAt (isClosed_singleton.isOpen_compl.mem_nhds ht))

theorem project_inner_smooth {t : Sphere 3} (ht : -t ≠ pole) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ projectInner t :=
  ((project_smooth ht).comp t (contMDiff_neg_sphere t)).neg

@[simp] theorem project_outer (v : Vector 3) : project (outer v) = v := by
  unfold outer project
  rw [(sphereProjection 3).right_inv (by rw [sphereProjection_target]; trivial),
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

@[simp] theorem project_inner (v : Vector 3) : projectInner (innerChart v) = v := by
  simp [projectInner,innerChart]

theorem outer_project {t : Sphere 3} (ht : t ≠ pole) : outer (project t) = t := by
  unfold outer project
  rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact (sphereProjection 3).left_inv (by rwa [sphereProjection_source])

theorem inner_project {t : Sphere 3} (ht : -t ≠ pole) : innerChart (projectInner t) = t := by
  simp [innerChart,projectInner,outer_project ht]

theorem outer_ne (v : Vector 3) : outer v ≠ pole := by
  change outer v ∈ ({spherePole 3}ᶜ : Set (Sphere 3))
  rw [← range_sphereProjection_symm]
  exact ⟨_,rfl⟩

def side : Vector 3 →ₗ[ℝ] Vector 4 :=
  (ℝ ∙ pole.val)ᗮ.subtype.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere pole)).repr.symm.toLinearEquiv.toLinearMap

theorem outer_val (v : Vector 3) :
    (outer v).val = (2 / (‖v‖^2 + 1)) • side v +
      ((‖v‖^2 - 1) / (‖v‖^2 + 1)) • pole.val := by
  unfold outer sphereProjection
  rw [stereographic'_symm_apply]
  change (‖side ((2:ℝ) • v)‖ ^ 2 + 4)⁻¹ • (4:ℝ) • side ((2:ℝ) • v) +
    (‖side ((2:ℝ) • v)‖ ^ 2 + 4)⁻¹ • (‖side ((2:ℝ) • v)‖ ^ 2 - 4) • pole.val = _
  have hn (w : Vector 3) : ‖side w‖ = ‖w‖ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere pole)).repr.symm.norm_map w
  simp only [hn,norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two),map_smul,smul_smul]
  congr 2 <;> field_simp <;> ring

@[simp] theorem inner_zero : innerChart 0 = pole := by
  apply Subtype.ext
  simp [innerChart,outer_val]

theorem inversion {v : Vector 3} (hv : v ≠ 0) :
    outer ((‖v‖ ^ 2)⁻¹ • v) = innerChart v := by
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h₁ : ‖(‖v‖ ^ 2)⁻¹ • v‖ = ‖v‖⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  apply Subtype.ext
  change _ = -(outer (-v)).val
  rw [outer_val,outer_val,h₁,norm_neg,map_smul,map_neg,smul_smul,smul_neg,neg_add,neg_neg,
    ← neg_smul]
  congr 2 <;> field_simp <;> ring

end Stereo
end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.Stereo.outer_smooth
#print axioms S3xS3.Analysis.Surgery.Stereo.inner_smooth
#print axioms S3xS3.Analysis.Surgery.Stereo.project_smooth
#print axioms S3xS3.Analysis.Surgery.Stereo.project_inner_smooth
#print axioms S3xS3.Analysis.Surgery.Stereo.inner_zero
#print axioms S3xS3.Analysis.Surgery.Stereo.inversion
