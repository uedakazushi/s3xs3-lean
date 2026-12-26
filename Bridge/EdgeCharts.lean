module
public import GlueEdges
public import CochainLift
public import Mathlib.Topology.IsLocalHomeomorph

/-! Descent of local edge primitives through charts and logarithmic covers. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.Hurewicz.Chains
open SphereSixComplex.StandardCircleHomologyLiftDegree
open scoped Topology ContinuousMap

namespace Cochains

local notation "I" => unitInterval
variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup G]

open Set Filter
variable {ω : Two X G} {P : Set X} {B : One X G} {f : C(Y,X)}

theorem AdaptedAt.map {Q D : Set Y} {y : Y} (h : AdaptedAt Q y)
    {g : Y → X} (hg : IsLocalHomeomorphOn g D) (ho : IsOpen D) (hy : y ∈ D)
    (hp : ∀ z ∈ D, g z ∈ P ↔ z ∈ Q) : AdaptedAt P (g y) := by
  obtain ⟨e,he,rfl⟩ := hg y hy
  intro V hV
  obtain ⟨W,hw,hy',hd,hs,hc⟩ := h _ (inter_mem (ho.mem_nhds hy)
    (inter_mem (e.open_source.mem_nhds he) ((e.continuousAt he) hV)))
  have hsub : W ⊆ e.source := fun _ hz ↦ (hd hz).2.1
  refine ⟨e '' W,e.isOpen_image_of_subset_source hw hsub,⟨y,hy',rfl⟩,
    image_subset_iff.mpr (fun _ hz ↦ (hd hz).2.2),
    (e.homeomorphOfImageSubsetSource hsub rfl).contractibleSpace_iff.mp hs,?_⟩
  have eq : W ∩ e ⁻¹' P = W ∩ Q := by
    ext z
    exact and_congr_right fun hz ↦ hp z (hd hz).1
  rw [← image_inter_preimage,eq]
  exact hc.image' (e.continuousOn.mono (inter_subset_left.trans hsub))

def Along (P : Set X) (ω : Two X G) (B : One X G) (f : C(Y,X)) : Prop :=
  ∃ c, Primitive ω f c ∧ ∀ p : C(I,Y), (∀ t, f (p t) ∈ P) → c p = B (f.comp p)

theorem Along.near (h : Along P ω B f) (hf : IsLocalHomeomorph f) (y : Y) :
    Near P ω B (f y) := by
  obtain ⟨c,hc,he⟩ := h
  let e := hf.localInverseAt y
  let g : C(e.source,Y) := ⟨_,continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩
  have hg : f.comp g = ContinuousMap.subtypeVal e.source :=
    ContinuousMap.ext fun t ↦ hf.apply_localInverseAt_of_mem t.property
  refine ⟨e.source,extendZero (pull g c),e.open_source,
    hf.apply_self_mem_localInverseAt_source,?_,?_⟩
  · intro σ hσ
    change δ (pull (ContinuousMap.subtypeVal e.source) (extendZero (pull g c))) (intoSet σ hσ) = _
    have H := hc.pull g
    rw [hg] at H
    rw [extendZero_pull]
    exact H _
  · intro p hp
    let q := intoSet p (fun t ↦ (hp t).1)
    have eq : f.comp (g.comp q) = p := by
      change (f.comp g).comp q = p
      rw [hg]; rfl
    change pull (ContinuousMap.subtypeVal e.source) (extendZero (pull g c)) q = _
    rw [extendZero_pull,pull,he,eq]
    intro t
    change (f.comp (g.comp q)) t ∈ P
    rw [eq]
    exact (hp t).2

theorem OnSet.pull {u : C(Z,X)} (h : OnSet ω B P) (hu : ∀ z, u z ∈ P) :
    Primitive ω u (pull u B) := fun σ ↦ h (u.comp σ) (fun t ↦ hu (σ t))

theorem Along.of_lift [SimplyConnectedSpace Z] {H : C(Z,Y)} {c : One Y G}
    (hb : OnSet ω B P) (hc : Primitive ω f c) (hp : ∀ z, f (H z) ∈ P)
    (hl : ∀ p : C(I,Y), (∀ t, f (p t) ∈ P) → ∃ q, H.comp q = p)
    (hd : ∀ a, Rel (pull (f.comp H) B) c H a → ∃ A : Y → G, ∀ z, A (H z) = a z) :
    Along P ω B f := by
  obtain ⟨a,ha⟩ := (hb.pull (u := f.comp H) hp).relate hc H (fun _ ↦ rfl)
  obtain ⟨A,hA⟩ := hd a ha
  refine ⟨c-grad A,hc.adjust _,?_⟩
  intro p h
  obtain ⟨q,rfl⟩ := hl p h
  change c (H.comp q) - (A (H (q 1)) - A (H (q 0))) = _
  rw [hA,hA,← ha,sub_sub_cancel]
  rfl

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.AdaptedAt.map
#print axioms S3xS3.Analysis.Cochains.Along.near
#print axioms S3xS3.Analysis.Cochains.Along.of_lift
