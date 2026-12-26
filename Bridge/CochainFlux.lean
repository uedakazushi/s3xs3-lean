module
public import CochainLift

/-! Commutators of lifted transformations and their functoriality. -/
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

/-- The commutator of two lifted transformations on an abelian fibre.
The value is independent of the chosen lifts on any path connected domain. -/
def Flux (b : One X G) (u v : C(X,X)) (k : G) : Prop :=
  ∃ a d : X → G, Rel b b u a ∧ Rel b b v d ∧
    ∀ x, d x + a (v x) - (a x + d (u x)) = k

variable {b : One X G} {c : One Y G} {u v w : C(X,X)} {k l : G}
  {a d : X → G} {f : C(X,Y)} {r : X → G}

theorem Flux.of_lifts [PathConnectedSpace X] (hu : Rel b b u a) (hv : Rel b b v d)
    (he : ∀ x, u (v x) = v (u x)) : ∃ k, Flux b u v k := by
  have h := hu.comp hv
  rw [show u.comp v = v.comp u from ContinuousMap.ext he] at h
  let z := Classical.arbitrary X
  exact ⟨_,a,d,hu,hv,fun x ↦ h.diff (hv.comp hu) x z⟩

theorem Flux.eval [PathConnectedSpace X] (h : Flux b u v k)
    (hu : Rel b b u a) (hv : Rel b b v d) (x : X) :
    d x + a (v x) - (a x + d (u x)) = k := by
  obtain ⟨a',d',ha,hd,hk⟩ := h
  rw [← hk x, sub_eq_iff_eq_add.mp (hu.diff ha (v x) x),
    sub_eq_iff_eq_add.mp (hv.diff hd (u x) x)]
  abel

theorem Flux.unique [PathConnectedSpace X] (h : Flux b u v k) (h' : Flux b u v l) :
    k = l := by
  obtain ⟨_,_,hu,hv,he⟩ := h'
  let x := Classical.arbitrary X
  exact (h.eval hu hv x).symm.trans (he x)

theorem Flux.self (hu : Rel b b u a) : Flux b u u 0 :=
  ⟨a,a,hu,hu,fun _ ↦ sub_self _⟩

theorem Flux.symm (h : Flux b u v k) : Flux b v u (-k) := by
  obtain ⟨a,d,ha,hd,he⟩ := h
  exact ⟨d,a,hd,ha,fun x ↦ by rw [← he x, neg_sub]⟩

theorem Flux.comp [PathConnectedSpace X] (h : Flux b u w k) (h' : Flux b v w l)
    (he : ∀ x, v (w x) = w (v x)) : Flux b (u.comp v) w (k+l) := by
  obtain ⟨a,d,ha,hd,hk⟩ := h
  obtain ⟨a',_,ha',-⟩ := id h'
  refine ⟨_,d,ha.comp ha',hd,fun x ↦ ?_⟩
  rw [← hk (v x), ← h'.eval ha' hd x]
  dsimp only [ContinuousMap.comp_apply]
  rw [he]
  abel

theorem Flux.pull {u' v' : C(Y,Y)} (h : Flux c u' v' k)
    (hf : Rel b c f r) (hu : ∀ x, f (u x) = u' (f x)) (hv : ∀ x, f (v x) = v' (f x))
    (he : ∀ x, u (v x) = v (u x)) : Flux b u v k := by
  obtain ⟨a',d',ha,hd,hk⟩ := h
  refine ⟨_,_,hf.change ha hu,hf.change hd hv,fun x ↦ ?_⟩
  rw [he, hu x, hv x, ← hk (f x)]
  abel

theorem Flux.zero_left (hu : Cochains.pull u b = b) (hv : Rel b b v d)
    (he : ∀ x, d (u x) = d x) : Flux b u v 0 := by
  refine ⟨0,d,Rel.zero.mpr hu,hv,fun x ↦ ?_⟩
  rw [he]
  simp

theorem Primitive.flux [SimplyConnectedSpace X] {M : Type} [TopologicalSpace M]
    {ω : Two M G} {p : C(X,M)} (hb : Primitive ω p b)
    (hu : ∀ x, p (u x) = p x) (hv : ∀ x, p (v x) = p x)
    (he : ∀ x, u (v x) = v (u x)) : ∃ k, Flux b u v k := by
  obtain ⟨_,ha⟩ := hb.relate hb u hu
  obtain ⟨_,hd⟩ := hb.relate hb v hv
  exact Flux.of_lifts ha hd he

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.Flux.unique
#print axioms S3xS3.Analysis.Cochains.Flux.comp
#print axioms S3xS3.Analysis.Cochains.Flux.pull
#print axioms S3xS3.Analysis.Cochains.Primitive.flux
