module
public import S3xS3.Volume
import Mathlib.Tactic.FieldSimp

/-! The determinant in regular charts, including moving translations. -/
@[expose] public section
noncomputable section
namespace S3xS3.Decagon
open scoped Topology

private def pr (i : Fin 3) : ComplexModel →L[ℂ] ℂ := PiLp.proj 2 _ i

/-- This describes the germ of a lifted map in coordinates (t,z,w). -/
def TriangularAt (G : ComplexModel → ComplexModel) (x : ComplexModel)
    (g u k l v : ℂ → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, G y 0 = g (y 0) ∧ G y 1 = y 1 + u (y 0) ∧
    G y 2 = k (y 0) * y 2 + l (y 0) * y 1 + v (y 0)

theorem triangular_det {G : ComplexModel → ComplexModel} {x : ComplexModel}
    {g u k l v : ℂ → ℂ} (ht : TriangularAt G x g u k l v)
    (hd : DifferentiableAt ℂ G x) (hg : DifferentiableAt ℂ g (x 0))
    (hu : DifferentiableAt ℂ u (x 0)) (hk : DifferentiableAt ℂ k (x 0))
    (hl : DifferentiableAt ℂ l (x 0)) (hv : DifferentiableAt ℂ v (x 0)) :
    LinearMap.det (fderiv ℂ G x).toLinearMap = deriv g (x 0) * k (x 0) := by
  let D := fderiv ℂ G x
  have first (y : ComplexModel) : D y 0 = deriv g (x 0) * y 0 := by
    have h := ((pr 0).hasFDerivAt.comp x hd.hasFDerivAt).unique
      ((hg.hasDerivAt.comp_hasFDerivAt x (pr 0).hasFDerivAt).congr_of_eventuallyEq
        (ht.mono (fun _ h => h.1)))
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) h
  have second (y : ComplexModel) : D y 1 = y 1 + deriv u (x 0) * y 0 := by
    have h := ((pr 1).hasFDerivAt.comp x hd.hasFDerivAt).unique
      (((pr 1).hasFDerivAt.add (hu.hasDerivAt.comp_hasFDerivAt x
        (pr 0).hasFDerivAt)).congr_of_eventuallyEq (ht.mono (fun _ h => h.2.1)))
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) h
  have third (y : ComplexModel) : D y 2 =
      k (x 0) * y 2 + x 2 * (deriv k (x 0) * y 0) +
      (l (x 0) * y 1 + x 1 * (deriv l (x 0) * y 0)) + deriv v (x 0) * y 0 := by
    have hk' := (hk.hasDerivAt.comp_hasFDerivAt x (pr 0).hasFDerivAt).mul
      (pr 2).hasFDerivAt
    have hl' := (hl.hasDerivAt.comp_hasFDerivAt x (pr 0).hasFDerivAt).mul
      (pr 1).hasFDerivAt
    have h := ((pr 2).hasFDerivAt.comp x hd.hasFDerivAt).unique
      (((hk'.add hl').add (hv.hasDerivAt.comp_hasFDerivAt x
        (pr 0).hasFDerivAt)).congr_of_eventuallyEq (ht.mono (fun _ h => h.2.2)))
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) h
  rw [← coordinateVolume_on_columns]
  change volumeBasis.det (fun j => D (EuclideanSpace.single j 1)) = _
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  have e (i : Fin 3) (z : ComplexModel) : volumeBasis.repr z i = z i := rfl
  simp [Module.Basis.toMatrix_apply, e, first, second, third]

/-- The automorphy factor is j³ on the base form coefficient, j⁻² on the
base derivative and j⁻¹ on the vertical determinant. -/
theorem regular_volume {G : ComplexModel → ComplexModel} {x : ComplexModel}
    {g u k l v f : ℂ → ℂ} {j : ℂ}
    (ht : TriangularAt G x g u k l v)
    (hd : DifferentiableAt ℂ G x) (hg : HasDerivAt g (1 / j^2) (x 0))
    (hu : DifferentiableAt ℂ u (x 0)) (hk : DifferentiableAt ℂ k (x 0))
    (hl : DifferentiableAt ℂ l (x 0)) (hv : DifferentiableAt ℂ v (x 0))
    (hj : j ≠ 0) (hscale : k (x 0) = 1 / j)
    (hf : f (g (x 0)) = f (x 0) * j^3) :
    f (x 0) = f (G x 0) * LinearMap.det (fderiv ℂ G x).toLinearMap := by
  rw [triangular_det ht hd hg.differentiableAt hu hk hl hv, hg.deriv,
    hscale, ht.self_of_nhds.1, hf]
  field_simp

/-- On a semistable chart the order (q,z,x) is chosen to match dt ∧ dz ∧ dw.
For q=xy the factor x cancels the pole of dx/x away from x=0. -/
theorem node_det {G : ComplexModel → ComplexModel} {x : ComplexModel}
    (hd : DifferentiableAt ℂ G x)
    (h : ∀ᶠ y in 𝓝 x, G y 0 = y 0 * y 1 ∧ G y 1 = y 2 ∧ G y 2 = y 0) :
    LinearMap.det (fderiv ℂ G x).toLinearMap = x 0 := by
  let D := fderiv ℂ G x
  have first (y : ComplexModel) : D y 0 = x 0 * y 1 + x 1 * y 0 := by
    have he := ((pr 0).hasFDerivAt.comp x hd.hasFDerivAt).unique
      (((pr 0).hasFDerivAt.mul (pr 1).hasFDerivAt).congr_of_eventuallyEq
        (h.mono (fun _ ht => ht.1)))
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) he
  have second (y : ComplexModel) : D y 1 = y 2 := by
    have he := ((pr 1).hasFDerivAt.comp x hd.hasFDerivAt).unique
      ((pr 2).hasFDerivAt.congr_of_eventuallyEq (h.mono (fun _ ht => ht.2.1)))
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) he
  have third (y : ComplexModel) : D y 2 = y 0 := by
    have he := ((pr 2).hasFDerivAt.comp x hd.hasFDerivAt).unique
      ((pr 0).hasFDerivAt.congr_of_eventuallyEq (h.mono (fun _ ht => ht.2.2)))
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) he
  rw [← coordinateVolume_on_columns]
  change volumeBasis.det (fun j => D (EuclideanSpace.single j 1)) = _
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  have e (i : Fin 3) (z : ComplexModel) : volumeBasis.repr z i = z i := rfl
  simp [Module.Basis.toMatrix_apply, e, first, second, third]

theorem node_volume {G : ComplexModel → ComplexModel} {x : ComplexModel}
    (hd : DifferentiableAt ℂ G x)
    (h : ∀ᶠ y in 𝓝 x, G y 0 = y 0 * y 1 ∧ G y 1 = y 2 ∧ G y 2 = y 0)
    (hx : x 0 ≠ 0) (f : ℂ → ℂ) :
    f (x 0 * x 1) = (f (G x 0) / G x 2) * LinearMap.det (fderiv ℂ G x).toLinearMap := by
  rw [node_det hd h, h.self_of_nhds.1, h.self_of_nhds.2.2, div_mul_cancel₀ _ hx]

end S3xS3.Decagon
