module
public import BoundaryMaps
public import ModelPoincare

/-! Vanishing of integral second homology and torsion freeness in the middle dimension. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Six
local notation "W" => ℂ × ℂ
local notation "I" => unitInterval
variable (S : Six) {G : Type} [AddCommGroup G]

variable {S} {ω : Two S.Model G} {b : One S.Model G}

theorem compatibleEdge.along_smooth (h : S.compatibleEdge ω b) (hω : Solvable ω) :
    Along S.openPart ω b S.smoothMap := by
  let _ := S.model_hausdorff
  exact Radius.smooth_along S.smoothMap_mem hω h.1 h.2.2.2 S.mid_point

theorem compatibleEdge.along_thin (h : S.compatibleEdge ω b) (hω : Solvable ω) (i : Fin 5) :
    Along S.openPart ω b (S.thinMap i) := by
  let _ := S.model_hausdorff
  exact Radius.node_along (S.thinMap_mem i) hω h.1 (h.2.1 _) (h.2.1 _)
    (S.thin_right i) (S.thin_left i)

theorem compatibleEdge.along_broad (h : S.compatibleEdge ω b) (hω : Solvable ω) (i : Bool) :
    Along S.openPart ω b (S.broadMap i) := by
  let _ := S.model_hausdorff
  cases i
  · exact Radius.node_along (S.broadMap_mem false) hω h.1 (h.2.1 _) h.2.2.1
      S.broad_zero S.broad_diag_other
  · exact Radius.node_along (S.broadMap_mem true) hω h.1 h.2.2.1 (h.2.1 _)
      S.broad_diag S.broad_zero_other

theorem compatibleEdge.near (h : S.compatibleEdge ω b) (hω : Solvable ω) :
    ∀ y, Near S.openPart ω b y := by
  refine S.model_cases (P := Near S.openPart ω b) ?_ ?_ ?_ ?_
  · exact fun y hy ↦ ⟨S.openPart,b,S.openPart_open,hy,h.1,fun _ _ ↦ rfl⟩
  · intro x hx
    have he : x 0 ∈ S.mid.disk := hx.symm ▸ S.mid.center
    have ht := (h.along_smooth hω).near S.smoothMap_local (⟨_,he⟩,x 1,x 2)
    change Near _ _ _ (S.central.view (triple (x 0) (x 1) (x 2))) at ht
    rwa [triple_e] at ht
  · intro i x hx
    have he : node x ∈ (S.rad i.castSucc).disk := hx.symm ▸ (S.rad _).center
    exact (h.along_thin hω i).near (S.thinMap_local i) ⟨x,he⟩
  · intro i x hx hz
    let y := triple (x 0) (x 1) (Analysis.L (x 2))
    have he : y ∈ (S.rad 5).cross := show node x ∈ (S.rad 5).disk by
      rw [hx]; exact (S.rad _).center
    have ht := (h.along_broad hω i).near (S.broadMap_local i) ⟨y,he⟩
    change Near _ _ _ ((S.broad i).view (triple (x 0) (x 1) (E (Analysis.L (x 2))))) at ht
    rwa [E_L hz,triple_e] at ht

variable (S)

theorem local_solution (hω : Solvable ω) : LocallyPrimitive ω := by
  obtain ⟨b,hb⟩ := S.compatible_edge hω
  exact glue_edges S.adapted (hb.near hω)

/-- Integral, including all torsion. -/
theorem hTwo : Subsingleton (S.Homology 2) :=
  hTwo_of_local (S.local_solution (universal_solvable S.Model))

theorem hFour_vanish : Subsingleton (S.Homology 4) := S.hFour S.hTwo

theorem hThree_free_of_torsion : Module.IsTorsionFree ℤ (S.Homology 3) :=
  S.hThree_torsionFree S.hTwo

theorem euler_middle : SphereSixComplex.integralHomologyEulerCharacteristicSix S.Model =
    2 - (Module.finrank ℤ (S.Homology 3) : ℤ) := S.euler S.hTwo

end Six


theorem integral_volume_model :
    ∃ S : Six, SimplyConnectedSpace S.Model ∧ CompactSpace S.Model ∧ T2Space S.Model ∧
      SecondCountableTopology S.Model ∧ HasTrivialCanonicalBundle S.Model ∧
      Subsingleton (S.Homology 2) ∧ Subsingleton (S.Homology 4) ∧
      Module.IsTorsionFree ℤ (S.Homology 3) := by
  obtain ⟨S⟩ := Six.exists_six
  exact ⟨S,S.simply,S.compact,S.model_hausdorff,S.model_second_countable,S.volume,
    S.hTwo,S.hFour_vanish,S.hThree_free_of_torsion⟩

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.compatibleEdge.near
#print axioms S3xS3.Analysis.Six.local_solution
#print axioms S3xS3.Analysis.Six.hTwo
#print axioms S3xS3.Analysis.Six.hFour_vanish
#print axioms S3xS3.Analysis.Six.hThree_free_of_torsion
#print axioms S3xS3.Analysis.Six.euler_middle
#print axioms S3xS3.Analysis.integral_volume_model
