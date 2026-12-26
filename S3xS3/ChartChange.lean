module
public import S3xS3.Presentation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Invertible changes of holomorphic volume parametrizations. -/
@[expose] public section
noncomputable section
namespace S3xS3
open Set Filter
open scoped ContDiff Topology

theorem jac_chain {f g : ComplexModel → ComplexModel} {x}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x)) :
    jac (g ∘ f) x = jac g (f x) * jac f x := by
  rw [jac,jac,jac,fderiv_comp x hg hf,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]

theorem jac_has_inverse {g : ComplexModel → ComplexModel} {x}
    (hg : ContDiffAt ℂ ω g x) (hn : jac g x ≠ 0) :
    ∃ L : ComplexModel ≃L[ℂ] ComplexModel, HasFDerivAt g (L : ComplexModel →L[ℂ] ComplexModel) x :=
  ⟨((fderiv ℂ g x).toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv,
    (hg.differentiableAt (by simp)).hasFDerivAt⟩

theorem jac_local {g : ComplexModel → ComplexModel} {x}
    (hg : ContDiffAt ℂ ω g x) (hn : jac g x ≠ 0) :
    IsLocalHomeomorphOn g {x} := by
  obtain ⟨L,hL⟩ := jac_has_inverse hg hn
  rintro _ rfl
  exact ⟨hg.toOpenPartialHomeomorph g hL (by simp),hg.mem_toOpenPartialHomeomorph_source hL _,rfl⟩

theorem local_congr {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f g : E → X} {x : E} (he : f =ᶠ[𝓝 x] g) (h : IsLocalHomeomorphOn g {x}) :
    IsLocalHomeomorphOn f {x} := by
  obtain ⟨e,hx,hg⟩ := h x rfl
  obtain ⟨s,hs,ho,hx'⟩ := mem_nhds_iff.mp he
  apply IsLocalHomeomorphOn.mk
  rintro _ rfl
  refine ⟨e.restrOpen s ho,⟨hx,hx'⟩,fun y hy => ?_⟩
  exact (show f y = g y from hs hy.2).trans (congrFun hg y)

theorem local_singleton {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {s : Set E} {x} (h : IsLocalHomeomorphOn f s) (hx : x ∈ s) :
    IsLocalHomeomorphOn f {x} := h.mono (singleton_subset_iff.mpr hx)

namespace Change

variable {X : Type*} {F H : ComplexModel → X} {a b : ComplexModel → ℂ} {x y : ComplexModel}

theorem symm (h : Change F H a b x y) (hn : a x ≠ 0) : Change H F b a y x := by
  obtain ⟨g,rfl,hg,he,ha⟩ := h
  obtain ⟨L,hL⟩ := jac_has_inverse hg (right_ne_zero_of_mul (ha ▸ hn))
  have hw : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let f := hg.localInverse hL hw
  have hf : ContDiffAt ℂ ω f (g x) := hg.to_localInverse hL hw
  have hx : f (g x) = x := hg.localInverse_apply_image hL hw
  have hr : g ∘ f =ᶠ[𝓝 (g x)] id := (hg.hasStrictFDerivAt' hL hw).eventually_right_inverse
  refine ⟨f,hx,hf,?_,?_⟩
  · have ht : Tendsto f (𝓝 (g x)) (𝓝 x) := by
      have htf := hf.continuousAt.tendsto
      rwa [hx] at htf
    filter_upwards [he.comp_tendsto ht,hr] with z hz hz'
    exact (congrArg H hz'.symm).trans hz.symm
  · have hj := jac_chain (hf.differentiableAt (by simp))
      (show DifferentiableAt ℂ g (f (g x)) by rw [hx]; exact hg.differentiableAt (by simp))
    rw [hx,show jac (g ∘ f) (g x) = 1 by rw [jac,hr.fderiv_eq,fderiv_id]; exact LinearMap.det_id] at hj
    rw [ha,mul_assoc,← hj,mul_one]

theorem local_map [TopologicalSpace X] (h : Change F H a b x y) (hn : a x ≠ 0)
    (hl : IsLocalHomeomorphOn H {y}) : IsLocalHomeomorphOn F {x} := by
  obtain ⟨g,rfl,hg,he,ha⟩ := h
  exact local_congr he (hl.comp (jac_local hg (right_ne_zero_of_mul (ha ▸ hn)))
    (by rintro _ rfl; exact rfl))

theorem eq (h : Change F H a b x y) : F x = H y := by
  obtain ⟨g,rfl,_,he,_⟩ := h
  exact he.eq_of_nhds

theorem congr {F' H' : ComplexModel → X} (h : Change F H a b x y)
    (hf : F' =ᶠ[𝓝 x] F) (hh : H' =ᶠ[𝓝 y] H) : Change F' H' a b x y := by
  obtain ⟨g,rfl,hg,he,ha⟩ := h
  exact ⟨g,rfl,hg,hf.trans (he.trans (hh.symm.comp_tendsto hg.continuousAt)),ha⟩

end Change

end S3xS3
