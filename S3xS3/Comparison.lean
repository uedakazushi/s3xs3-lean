module

public import S3xS3.Statement
public import S3xS3.Independent

/-! Match the fixed goal with the separately compiled assertion. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff
open Manifold

namespace IndependentVolumeCheck

private theorem chart_test [ChartedSpace V X]
    (η : (x : X) → ContinuousAlternatingMap ℂ (TangentSpace 𝓘(ℂ,V) x) ℂ (Fin 3))
    (p : X) :
    ContDiffOn ℂ ω (S3xS3.chartCoefficient η p) (extChartAt 𝓘(ℂ,V) p).target ↔
    AnalyticOnNhd ℂ
      (fun z : V ↦ η ((chartAt V p).symm z)
        (fun i : Fin 3 ↦ mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) (chartAt V p).symm z
          (EuclideanSpace.single i (1 : ℂ))))
      (chartAt V p).target := by
  have ht : (extChartAt 𝓘(ℂ,V) p).target = (chartAt V p).target := by simp
  rw [ht,contDiffOn_omega_iff_analyticOn (chartAt V p).open_target.uniqueDiffOn,
    (chartAt V p).open_target.analyticOn_iff_analyticOnNhd]
  rfl

theorem compare : S3xS3.Target ↔ assertion := by
  constructor
  · rintro ⟨atlas,analytic,⟨e,he⟩,η,hη,hhol⟩
    have hf : (e : X → X) = id := funext he
    have hb : (e.symm : X → X) = id := by
      funext y
      exact (he (e.symm y)).symm.trans (e.apply_symm_apply y)
    exact ⟨atlas,analytic,hf ▸ e.contMDiff,hb ▸ e.symm.contMDiff,η,hη,
      fun p ↦ (chart_test η p).mp (hhol p)⟩
  · rintro ⟨atlas,analytic,hf,hb,η,hη,hhol⟩
    let e : X ≃ₘ⟮𝓘(ℝ,V), (𝓡 3).prod (𝓡 3)⟯ X :=
      { toEquiv := Equiv.refl X
        contMDiff_toFun := hf
        contMDiff_invFun := hb }
    exact ⟨atlas,analytic,⟨e,fun _ ↦ rfl⟩,η,hη,fun p ↦ (chart_test η p).mpr (hhol p)⟩

end IndependentVolumeCheck
