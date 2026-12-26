module
public import EmbeddedBelt
public import SurgeryBelt
public import Wikipedia.HopfProblem.DegreeCollapseTwoSphereHomotopyIsotopy

/-! A framed three-sphere surgery yielding the standard six-sphere started on the standard product. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology

open Wikipedia.HopfProblem Wikipedia.HopfProblem.SingularMayerVietoris
open Wikipedia.HopfProblem.SphereHomology
namespace Surgery

open FramedSurgery
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Vector 6) M]
  {A : Face M}

theorem inverse_surgery (d : SmoothBoundaryData (E := Vector 4) A 2) :
    let _ := d.charted
    Nonempty (Result A ≃ₘ⟮𝓡 6,𝓡 6⟯ Sphere 6) →
      Nonempty (M ≃ₘ⟮𝓡 6,S3xS3.P⟯ SphereProduct) := by
  let _ := d.charted
  dsimp only
  rintro ⟨D⟩
  obtain ⟨f,he,hi,hl⟩ := actual_belt d
  let L := someSplit
  have hf (s) := (hl s).comp (𝓡 6) (Sphere 6) (D.isLocalDiffeomorph _)
  obtain ⟨hγ,hγd⟩ := embedded_belt (f := D ∘ f) hf
  obtain ⟨hδ,hδd⟩ := embedded_belt (f := L.tube) (fun _ ↦ tube_local L _)
  let γ : C(Sphere 2,Sphere 6) := ⟨(D ∘ f) ∘ center,hγ.continuous⟩
  let δ : C(Sphere 2,Sphere 6) := ⟨L.tube ∘ center,hδ.continuous⟩
  obtain ⟨e⟩ := embedding (M := Sphere 6)
  obtain ⟨r⟩ := retraction e
  obtain ⟨F,_,hF⟩ :=
    DegreeCollapse.TwoSpherePerturbation.exists_native_isotopy_of_two_sphere_homotopy e r
      (by decide) γ δ hγ (D.injective.comp hi) hγd hδ (belt_injective L) hδd
      (belt_homotopy γ δ)
  have hb (s : Sphere 2) : (D.trans F) (onBelt A s) = L.belt s :=
    (congrArg (D.trans F) (he (diskCenter s)).symm).trans (hF s)
  obtain ⟨a⟩ := align_of_belt d (D.trans F) L hb
  exact ⟨a.product⟩

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.inverse_surgery
