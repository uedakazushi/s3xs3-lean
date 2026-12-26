module
public import StraightCoordinates
public import Wikipedia.HopfProblem.SecondHurewiczSimplyConnectedIso
public import Wikipedia.HopfProblem.SphereHomologyVanishing
public import Wikipedia.NoExoticSixSphere.Topology.SimplyConnectedSphere

/-! Both belt embeddings are smooth immersions and homotopic in the six-sphere. -/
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

local instance : SimplyConnectedSpace (Sphere 6) := EuclideanSphere.simplyConnectedSpace 4

theorem belt_homotopy (f g : C(Sphere 2,Sphere 6)) : f.Homotopic g := by
  let _ : Subsingleton (SingularHomology (Sphere 6) 2) :=
    unitSphere_homology_subsingleton 5 2 (by decide) (by decide)
  have h (x : Sphere 6) : Subsingleton (π_ 2 (Sphere 6) x) :=
    ((SecondHurewicz.SimplyConnected.hurewiczLinearEquiv x).injective.subsingleton :
      Subsingleton (Additive (π_ 2 (Sphere 6) x)))
  let _ := h (f (spherePole 2))
  let _ := h (g (spherePole 2))
  have hf := SmoothCube.sphereMap_nullhomotopic_of_subsingleton (by decide) f
  have hg := SmoothCube.sphereMap_nullhomotopic_of_subsingleton (by decide) g
  have hc : (ContinuousMap.const (Sphere 2) (f (spherePole 2))).Homotopic
      (ContinuousMap.const _ (g (spherePole 2))) :=
    ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _)
  exact hf.trans (hc.trans hg.symm)

theorem center_smooth : ContMDiff (𝓡 2) tubeModel ∞ center :=
  contMDiff_const.prodMk contMDiff_id

theorem embedded_belt {f : Tube → Sphere 6}
    (h : ∀ s, IsLocalDiffeomorphAt tubeModel (𝓡 6) ∞ f (center s)) :
    ContMDiff (𝓡 2) (𝓡 6) ∞ (f ∘ center) ∧
      ∀ s, Injective (mfderiv (𝓡 2) (𝓡 6) (f ∘ center) s) := by
  refine ⟨fun s ↦ (h s).contMDiffAt.comp s (center_smooth s),fun s ↦ ?_⟩
  rw [mfderiv_comp s ((h s).mdifferentiableAt (by simp))
    ((center_smooth s).mdifferentiableAt (by simp))]
  have hi : Injective (mfderiv (𝓡 2) tubeModel center s) := by
    unfold center tubeModel
    rw [mfderiv_prod_right]
    exact fun _ _ h ↦ congrArg Prod.snd h
  exact ((h s).mfderivToContinuousLinearEquiv (by simp)).injective.comp hi

theorem belt_injective (L : Split) : Injective (L.tube ∘ center) := by
  intro s t h
  have he := congrArg (Radial.read L) h
  simp only [comp_apply,Split.tube,Radial.read_place] at he
  exact congrArg Prod.snd he

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.belt_homotopy
#print axioms S3xS3.Analysis.Surgery.embedded_belt
#print axioms S3xS3.Analysis.Surgery.belt_injective
