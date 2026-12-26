module
public import RadialCharts
public import TauCeti.AlgebraicTopology.UniversalCover.Covering
public import SphereSixComplex.Prerequisites.Topology.Manifold.LocallyContractible

/-! Detection of simple connectivity on the dense regular bundle. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open TauCeti

namespace Six
variable (S : Six)

/-- Lifting the inclusion of the core through a covering suffices for a section. -/
theorem section_of_core {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model}
    (hp : IsCoveringMap p) {f : S.Regular → Y} (hf : ContinuousOn f S.coreSet)
    (he : ∀ x ∈ S.coreSet, p (f x) = S.embed x) :
    ∃ σ : S.Model → Y, Continuous σ ∧ Function.RightInverse σ p := by
  let := S.model_hausdorff
  let := Lifts.hausdorff hp
  apply S.glue.lift_section f
  intro i
  have hc : ContinuousOn (f ∘ (S.piece i).param)
      ((S.piece i).domain ∩ (S.piece i).live) := by
    apply hf.comp
    · intro x hx
      exact ((S.location i).local_map hx.1 hx.2 |>.continuousAt (mem_singleton x)).continuousWithinAt
    · exact fun x hx => (S.location i).nonzero _ hx.1 hx.2
  have hq (x) (hx : x ∈ (S.piece i).domain ∩ (S.piece i).live) :
      p ((f ∘ (S.piece i).param) x) = S.glue.param i x :=
    (he _ ((S.location i).nonzero _ hx.1 hx.2)).trans (S.embed_param hx.1 hx.2)
  cases i with
  | none => exact ⟨_, hc.mono (fun _ hx => ⟨hx,trivial⟩),
      fun x hx => hq x ⟨hx,trivial⟩,fun _ _ => rfl⟩
  | some i =>
    exact (S.end_radial i.1 i.2).extend hp (S.glue.param_local (some i)).continuousOn hc hq

theorem locally_path : LocallyPathConnectedSpace S.Model :=
  ChartedSpace.locallyPathConnectedSpace ComplexModel _

theorem semilocally_simply : SemilocallySimplyConnectedSpace S.Model := by
  let : StronglyLocallyContractibleSpace ComplexModel :=
    normedSpace_stronglyLocallyContractibleSpace
  exact ChartedSpace.semilocallySimplyConnectedSpace (H := ComplexModel)

/-- Use the pointed universal cover. A section forces the projection to be
a homeomorphism by uniqueness of lifts on the connected covering space. -/
theorem simply_of_lift (x : S.Model)
    (hl : ∀ {Y : Type} [TopologicalSpace Y] (p : Y → S.Model), IsCoveringMap p →
      ∀ y : Y, p y = x → ∃ f : S.Regular → Y, ContinuousOn f S.coreSet ∧
        ∀ z ∈ S.coreSet, p (f z) = S.embed z) : SimplyConnectedSpace S.Model := by
  let := S.locally_path
  let := S.semilocally_simply
  let p : UniversalCover x → S.Model := UniversalCover.proj
  have hp : IsCoveringMap p := UniversalCover.isCoveringMap x
  obtain ⟨f,hf,he⟩ := hl p hp (UniversalCover.basepointLift x) (UniversalCover.proj_basepointLift x)
  obtain ⟨g,hg,hr⟩ := S.section_of_core hp hf he
  have h : g ∘ p = id := hp.eq_of_comp_eq (hg.comp hp.continuous) continuous_id
    (funext fun z => hr (p z)) (g x) (congrArg g (hr x))
  let e : UniversalCover x ≃ₜ S.Model :=
    ⟨⟨p,g,fun z => congr_fun h z,hr⟩,hp.continuous,hg⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.section_of_core
#print axioms S3xS3.Analysis.Six.semilocally_simply
#print axioms S3xS3.Analysis.Six.simply_of_lift
