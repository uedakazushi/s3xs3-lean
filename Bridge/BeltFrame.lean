module
public import BeltCoordinates
public import Wikipedia.NoExoticSixSphere.OrthogonalSecondHomotopy
public import Wikipedia.SmoothSixDPoincare.SmoothHomotopyCollars
public import Wikipedia.SmoothSixDPoincare.SmoothConnectingCurve

/-! Smooth the nullhomotopy of a rank-four normal coordinate change over the belt. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology

namespace Surgery

open TopologicalSpace CurveImmersion

abbrev Operator := Vector 4 →L[ℝ] Vector 4
abbrev Aut := Vector 4 ≃L[ℝ] Vector 4

def automorphisms : Opens Operator := ⟨{A | A.IsInvertible},ContinuousLinearEquiv.isOpen⟩

theorem linear_unit {A : Operator} (h : Injective A) : A.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h)),rfl⟩

theorem frame_path (A : Sphere 2 → Operator) (hs : ContMDiff (𝓡 2) 𝓘(ℝ,Operator) ∞ A)
    (hi : ∀ v, Injective (A v)) :
    ∃ (H : ℝ × Sphere 2 → Operator) (e : Aut),
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,Operator) ∞ H ∧ (∀ p, Injective (H p)) ∧
      (∀ v, H (0,v) = A v) ∧ ∀ v, H (1,v) = e.toContinuousLinearMap := by
  let f : C(Sphere 2,automorphisms) := ⟨fun x ↦ ⟨A x,linear_unit (hi x)⟩,
    hs.continuous.subtype_mk _⟩
  obtain ⟨c,⟨h⟩⟩ := nullhomotopic_of_orthogonal_nullhomotopic 4
    OrthogonalSecondHomotopy.rankFour_nullhomotopic f
  obtain ⟨e,he⟩ := c.property
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,Operator) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff automorphisms _).mp hs
  let g : C(Sphere 2,automorphisms) := ContinuousMap.const _ c
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ,Operator) ∞ g := contMDiff_const
  obtain ⟨K,hK,_,_⟩ := ManifoldSmoothing.exists_smooth_homotopy_with_collars hf hg h
  let H := fun p : ℝ × Sphere 2 ↦ (K (smoothTime p.1,p.2)).val
  refine ⟨H,e,?_,?_,?_,?_⟩
  · exact contMDiff_subtype_val.comp
      (hK.comp ((contMDiff_smoothTime.comp contMDiff_fst).prodMk contMDiff_snd))
  · intro p
    have hu : (H p).IsInvertible := (K (smoothTime p.1,p.2)).property
    obtain ⟨a,ha⟩ := hu
    rw [← ha]
    exact a.injective
  · intro v
    simp only [H,smoothTime_zero,K.apply_zero]
    rfl
  · intro v
    simp only [H,smoothTime_one,K.apply_one]
    exact he.symm

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.frame_path
