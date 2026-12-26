module

public import S3xS3.Statement

/-! An independent formulation of the mathematical assertion. Only mathlib
constants occur in its definition. The two identity maps have explicit
source and target models. No construction module is imported here. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff
open Manifold

namespace IndependentVolumeCheck

abbrev S := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
abbrev X := S × S
abbrev V := EuclideanSpace ℂ (Fin 3)

def assertion : Prop :=
  ∃ (_ : ChartedSpace V X) (_ : IsManifold 𝓘(ℂ,V) ω X),
    ContMDiff 𝓘(ℝ,V) ((𝓡 3).prod (𝓡 3)) ∞ (@id X) ∧
    ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ,V) ∞ (@id X) ∧
    ∃ η : (x : X) → ContinuousAlternatingMap ℂ (TangentSpace 𝓘(ℂ,V) x) ℂ (Fin 3),
      (∀ x, η x ≠ 0) ∧
      ∀ p : X, ContDiffOn ℂ ω
        (fun z : V ↦ η ((extChartAt 𝓘(ℂ,V) p).symm z)
          (fun i : Fin 3 ↦ mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) (extChartAt 𝓘(ℂ,V) p).symm z
            (EuclideanSpace.single i (1 : ℂ))))
        (extChartAt 𝓘(ℂ,V) p).target

theorem compare : S3xS3.Target ↔ assertion := by
  constructor
  · rintro ⟨atlas,analytic,⟨e,he⟩,η,hη,hhol⟩
    have hf : (e : X → X) = id := funext he
    have hb : (e.symm : X → X) = id := by
      funext y
      exact (he (e.symm y)).symm.trans (e.apply_symm_apply y)
    exact ⟨atlas,analytic,hf ▸ e.contMDiff,hb ▸ e.symm.contMDiff,η,hη,hhol⟩
  · rintro ⟨atlas,analytic,hf,hb,η,hη,hhol⟩
    let e : X ≃ₘ⟮𝓘(ℝ,V), (𝓡 3).prod (𝓡 3)⟯ X :=
      { toEquiv := Equiv.refl X
        contMDiff_toFun := hf
        contMDiff_invFun := hb }
    exact ⟨atlas,analytic,⟨e,fun _ ↦ rfl⟩,η,hη,hhol⟩

end IndependentVolumeCheck
