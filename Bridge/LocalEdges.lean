module
public import RemovableEdges
public import Prism
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Local comparison of extensions of edge primitives on a dense regular part. -/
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

/-- Small contractible neighborhoods can be chosen to have path connected
nonempty intersection with the regular part. -/
def AdaptedAt (P : Set X) (x : X) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
    ContractibleSpace W ∧ IsPathConnected (W ∩ P)

def Adapted (P : Set X) : Prop := ∀ x, AdaptedAt P x

def OnSet (ω : Two X G) (b : One X G) (V : Set X) : Prop :=
  ∀ σ : C(simplex 2,X), (∀ t, σ t ∈ V) → δ b σ = ω σ

structure Piece (P : Set X) (ω : Two X G) (B : One X G) (V : Set X) (b : One X G) : Prop where
  equation : OnSet ω b V
  agrees : ∀ p : C(I,X), (∀ t, p t ∈ V ∩ P) → b p = B p

def Near (P : Set X) (ω : Two X G) (B : One X G) (x : X) : Prop :=
  ∃ (V : Set X) (b : One X G), IsOpen V ∧ x ∈ V ∧ Piece P ω B V b

variable {ω : Two X G} {b c B : One X G} {V W P : Set X}

/-- The difference of two extensions on a small ball is a gradient whose
potential can be chosen zero throughout the regular part. -/
theorem Piece.difference (hb : Piece P ω B V b) (hc : Piece P ω B W c)
    {D : Set X} (hD : D ⊆ V ∩ W) (h₁ : ContractibleSpace D)
    (h₂ : IsPathConnected (D ∩ P)) :
    ∃ a : X → G, (∀ x ∈ D ∩ P, a x = 0) ∧
      ∀ p : C(I,X), (∀ t, p t ∈ D) → b p - c p = grad a p := by
  classical
  have he : Closed (pull (ContinuousMap.subtypeVal D) (b-c)) := by
    intro σ
    rw [δ_pull,δ_sub,hb.equation _ (fun t ↦ (hD (σ t).property).1),
      hc.equation _ (fun t ↦ (hD (σ t).property).2),sub_self]
  obtain ⟨r,hr⟩ := he.exact
  let u (x : X) := if h : x ∈ D then r ⟨x,h⟩ else 0
  have hu (p : C(I,X)) (hp : ∀ t, p t ∈ D) : b p - c p = u (p 1) - u (p 0) := by
    unfold u
    rw [dite_eq_left (hp 1),dite_eq_left (hp 0)]
    exact hr (intoSet p hp)
  obtain ⟨z,hz⟩ := h₂.nonempty
  refine ⟨fun x ↦ u x - u z,?_,fun p hp ↦ ?_⟩
  · intro x hx
    obtain ⟨p,hp⟩ := h₂.joinedIn z hz x hx
    have h := hu p.toContinuousMap (fun t ↦ (hp t).1)
    rw [hb.agrees _ (fun t ↦ ⟨(hD (hp t).1).1,(hp t).2⟩),
      hc.agrees _ (fun t ↦ ⟨(hD (hp t).1).2,(hp t).2⟩),sub_self] at h
    change 0 = u (p 1) - u (p 0) at h
    rw [Path.source,Path.target] at h
    exact h.symm
  · rw [hu p hp]
    exact (sub_sub_sub_cancel_right _ _ _).symm

theorem Adapted.escape (hP : Adapted P) {x : X} {U : Set X} (h : U ∈ 𝓝 x) :
    ∃ p : C(I,X), p 0 = x ∧ p 1 ∈ P ∧ ∀ t, p t ∈ U := by
  obtain ⟨D,_,hx,hd,hs,hc⟩ := hP x U h
  obtain ⟨y,hy⟩ := hc.nonempty
  have h₁ : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨p,hp⟩ := h₁.joinedIn x hx y hy.1
  exact ⟨p.toContinuousMap,p.source,p.target.symm ▸ hy.2,fun t ↦ hd (hp t)⟩

theorem closed_zero (hb : OnSet ω b V) (hc : OnSet ω c V)
    (h : ∀ x ∈ V, ∃ U ∈ 𝓝 x, ∀ p : C(I,X), (∀ t, p t ∈ U) → b p = c p)
    (p : C(I,X)) (hp : ∀ t, p t ∈ V) : b p = c p := by
  let _ := contract_I
  let _ : LocallyPathConnectedSpace I :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have he : Closed (pull p (b-c)) := by
    intro σ
    rw [δ_pull,δ_sub,hb _ (fun t ↦ hp (σ t)),hc _ (fun t ↦ hp (σ t)),sub_self]
  obtain ⟨a,ha⟩ := he.exact
  have hloc : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨U,hU,hu⟩ := h _ (hp t)
    obtain ⟨D,⟨hD,ht,hd⟩,hs⟩ := (isOpen_isPathConnected_basis t).mem_iff.mp
      (p.continuous.continuousAt hU)
    filter_upwards [hD.mem_nhds ht] with y hy
    obtain ⟨q,hq⟩ := hd.joinedIn t ht y hy
    have he' : b (p.comp q.toContinuousMap) - c (p.comp q.toContinuousMap) =
        a (q 1) - a (q 0) := ha q.toContinuousMap
    rw [hu _ (fun s ↦ @hs (q s) (hq s)),sub_self,Path.target,Path.source] at he'
    exact sub_eq_zero.mp he'.symm
  have h₁ : b p - c p = a 1 - a 0 := ha (.id _)
  rw [hloc.apply_eq_of_preconnectedSpace 1 0,sub_self] at h₁
  exact sub_eq_zero.mp h₁

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.Piece.difference
#print axioms S3xS3.Analysis.Cochains.Adapted.escape
#print axioms S3xS3.Analysis.Cochains.closed_zero
