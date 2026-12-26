module

public import S3xS3.Volume
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import ForMathlib.Geometry.Manifold.AtlasTransport
public import ForMathlib.Geometry.Manifold.RestrictScalars

/-!
# Transport a volume atlas to the standard product

We use the transported charts and real restriction from deancureton/sphere-six-complex.
Only the two ForMathlib modules above are used. Neither Challenge nor Solution is imported.
-/

@[expose] public section

open Manifold
open scoped ContDiff Manifold

namespace S3xS3

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ComplexModel X]

section Pullback

variable [ChartedSpace ComplexModel Y]

/-- Pull back a pointwise form by the complex differential. -/
def pullTop (k : Y → X) (η : TopForm X) : TopForm Y :=
  fun y => (η (k y)).compContinuousLinearMap (mfderiv I I k y)

/-- The coefficient along a parametrization, including the inverse chart case. -/
def paramCoeff (η : TopForm X) (f : ComplexModel → X) (z : ComplexModel) : ℂ :=
  η (f z) (fun j => mfderiv I I f z (EuclideanSpace.single j 1))

theorem paramCoeff_pullTop (η : TopForm X) (k : Y → X) (f : ComplexModel → Y)
    (z : ComplexModel) (hk : MDifferentiableAt I I k (f z))
    (hf : MDifferentiableAt I I f z) :
    paramCoeff (pullTop k η) f z = paramCoeff η (k ∘ f) z := by
  unfold paramCoeff
  rw [mfderiv_comp z hk hf]
  rfl

theorem pullTop_ne_zero (e : Y ≃ₘ^ω⟮I, I⟯ X) (η : TopForm X)
    (hη : ∀ x, η x ≠ 0) (y : Y) : pullTop e η y ≠ 0 := by
  have hs : Function.Surjective (mfderiv I I e y) :=
    (e.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_surjective
      (x := y) (Set.mem_univ _)
  intro hz
  apply hη (e y)
  apply ContinuousAlternatingMap.ext
  intro v
  let w := fun j => (hs (v j)).choose
  have hw : mfderiv I I e y ∘ w = v :=
    funext fun j => (hs (v j)).choose_spec
  have hzero : η (e y) (mfderiv I I e y ∘ w) = 0 := by
    change pullTop e η y w = 0
    rw [hz]
    rfl
  rw [hw] at hzero
  exact hzero

end Pullback

variable [IsManifold I ω X]

/-- Charts on the transported manifold have exactly the original coefficient functions
on exactly the original chart targets. -/
theorem transport_volume (h : X ≃ₜ Y) (hK : HasTrivialCanonicalBundle X) :
    letI : ChartedSpace ComplexModel Y := transportChartedSpace h
    letI : IsManifold I ω Y := isManifold_transportChartedSpace h
    HasTrivialCanonicalBundle Y := by
  let _ : ChartedSpace ComplexModel Y := transportChartedSpace h
  let _ : IsManifold I ω Y := isManifold_transportChartedSpace h
  let t : X ≃ₘ^ω⟮I, I⟯ Y := transportDiffeomorph h
  obtain ⟨η, hn, ha⟩ := hK
  refine ⟨pullTop t.symm η, pullTop_ne_zero t.symm η hn, ?_⟩
  intro y
  have hc : chartAt ComplexModel y = h.symm.toOpenPartialHomeomorph.trans
      (chartAt ComplexModel (h.symm y)) := rfl
  have ht : (extChartAt I y).target = (extChartAt I (h.symm y)).target := by
    rw [extChartAt_target, extChartAt_target, hc]
    rw [OpenPartialHomeomorph.trans_target,
      show h.symm.toOpenPartialHomeomorph.target = Set.univ from rfl,
      Set.preimage_univ, Set.inter_univ]
  have hf : t.symm ∘ (extChartAt I y).symm = ⇑(extChartAt I (h.symm y)).symm := by
    funext z
    change h.symm (h ((extChartAt I (h.symm y)).symm z)) = _
    exact h.symm_apply_apply _
  have ha' := ha (h.symm y)
  rw [← ht] at ha'
  apply ha'.congr
  intro z hz
  have hd : MDifferentiableAt I I (extChartAt I y).symm z :=
    (mdifferentiableOn_extChartAt_symm (I := I) (x := y)).mdifferentiableAt
      (extChartAt_target_mem_nhds' hz)
  change paramCoeff (pullTop t.symm η) (extChartAt I y).symm z =
    paramCoeff η (extChartAt I (h.symm y)).symm z
  rw [paramCoeff_pullTop η t.symm _ z (t.symm.mdifferentiable (by simp) _) hd, hf]

/-- Once an abstract complex threefold with a volume form and a smooth identification
has been constructed, no extra compatibility datum on the product is required. -/
theorem target_of_diffeomorph (d : X ≃ₘ⟮R, P⟯ SphereProduct)
    (hK : HasTrivialCanonicalBundle X) : Target := by
  let h : X ≃ₜ SphereProduct := d.toHomeomorph
  let c : ChartedSpace ComplexModel SphereProduct := transportChartedSpace h
  let m : IsManifold I ω SphereProduct := isManifold_transportChartedSpace h
  refine ⟨c, m, ?_, transport_volume h hK⟩
  let _ : IsManifold R ∞ X := isManifoldRealOfComplex (inferInstance : IsManifold I ∞ X)
  let t : X ≃ₘ⟮R, R⟯ SphereProduct := transportDiffeomorph h
  refine ⟨t.symm.trans d, fun y => ?_⟩
  change d (d.symm y) = y
  exact d.apply_symm_apply y

/-- An equivalent construction goal in which no atlas on the product is prescribed. -/
theorem target_iff_exists_model :
    Target ↔ ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace ComplexModel M) (_ : IsManifold I ω M),
      HasTrivialCanonicalBundle M ∧ Nonempty (M ≃ₘ⟮R, P⟯ SphereProduct) := by
  constructor
  · rintro ⟨c, m, ⟨d, _⟩, hK⟩
    exact ⟨SphereProduct, inferInstance, c, m, hK, ⟨d⟩⟩
  · rintro ⟨M, top, c, m, hK, ⟨d⟩⟩
    exact target_of_diffeomorph d hK

/-- A model, an identification of the underlying smooth manifold, and the
scalar gluing criterion are exactly the required data. -/
theorem target_iff_atlas :
    Target ↔ ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace ComplexModel M) (_ : IsManifold I ω M),
      Nonempty (M ≃ₘ⟮R, P⟯ SphereProduct) ∧
      ∃ a : M → ComplexModel → ℂ,
        (∀ p, ContDiffOn ℂ ω (a p) (extChartAt I p).target) ∧
        (∀ p, ∀ z ∈ (extChartAt I p).target, a p z ≠ 0) ∧ JacobianCocycle a := by
  rw [target_iff_exists_model]
  simp only [hasTrivialCanonicalBundle_iff_jacobianCocycle, and_comm]


end

end S3xS3

#print axioms S3xS3.target_of_diffeomorph
#print axioms S3xS3.target_iff_exists_model

#print axioms S3xS3.target_iff_atlas
