module
public import EdgeCochain

/-! Comparisons of edge primitives and their vertex corrections. -/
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

/-- Vertex correction between two edge cochains under a continuous map. -/
def Rel (b : One X G) (c : One Y G) (f : C(X,Y)) (a : X → G) : Prop :=
  ∀ p : C(I,X), c (f.comp p) - b p = a (p 1) - a (p 0)

variable {b : One X G} {c : One Y G} {d : One Z G} {f : C(X,Y)} {g : C(Y,Z)}
  {a a' : X → G} {u v w : C(X,X)}

theorem Rel.id (b : One X G) : Rel b b (.id X) 0 :=
  fun _ ↦ (sub_self _).trans (sub_self _).symm

theorem Rel.comp {r : Y → G} (hg : Rel c d g r) (hf : Rel b c f a) :
    Rel b d (g.comp f) (fun x ↦ a x + r (f x)) := by
  intro p
  have he : d (g.comp (f.comp p)) - c (f.comp p) = r (f (p 1)) - r (f (p 0)) :=
    hg (f.comp p)
  calc
    _ = (c (f.comp p) - b p) + (d (g.comp (f.comp p)) - c (f.comp p)) := by
      change d (g.comp (f.comp p)) - b p = _
      abel
    _ = _ := by rw [he,hf]; dsimp only; abel

theorem Rel.offset (hf : Rel b c f a) (k : G) : Rel b c f (fun x ↦ a x + k) := by
  intro p
  rw [hf,add_sub_add_right_eq_sub]

theorem Rel.adjust (hf : Rel b c f a) (r : X → G) (s : Y → G) :
    Rel (b - grad r) (c - grad s) f (fun x ↦ a x + r x - s (f x)) := by
  intro p
  simp only [Pi.sub_apply,grad,ContinuousMap.comp_apply]
  calc
    _ = (c (f.comp p) - b p) + (r (p 1) - r (p 0)) - (s (f (p 1)) - s (f (p 0))) := by abel
    _ = _ := by rw [hf]; abel

theorem Rel.diff [PathConnectedSpace X] (h : Rel b c f a) (h' : Rel b c f a')
    (x y : X) : a x - a' x = a y - a' y := by
  let p := PathConnectedSpace.somePath y x
  have he := (h p.toContinuousMap).symm.trans (h' p.toContinuousMap)
  change a (p 1) - a (p 0) = a' (p 1) - a' (p 0) at he
  rw [Path.target, Path.source] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

theorem Rel.eq [PathConnectedSpace X] (h : Rel b c f a) (h' : Rel b c f a')
    (x : X) (hx : a x = a' x) : a = a' := by
  funext y
  exact sub_eq_zero.mp ((h.diff h' y x).trans (sub_eq_zero.mpr hx))

theorem Rel.change {u' : C(Y,Y)} {r : Y → G} (h : Rel b c f a) (hu : Rel c c u' r)
    (he : ∀ x, f (u x) = u' (f x)) :
    Rel b b u (fun x ↦ a x + r (f x) - a (u x)) := by
  have hm := hu.comp h
  rw [show u'.comp f = f.comp u from ContinuousMap.ext (fun x ↦ (he x).symm)] at hm
  intro p
  have hn : c ((f.comp u).comp p) - b (u.comp p) = a (u (p 1)) - a (u (p 0)) :=
    h (u.comp p)
  calc
    _ = (c ((f.comp u).comp p) - b p) - (c ((f.comp u).comp p) - b (u.comp p)) := by abel
    _ = _ := by rw [hn,hm]; dsimp only; abel

theorem Rel.zero : Rel b c f 0 ↔ pull f c = b := by
  constructor
  · intro h
    funext p
    exact sub_eq_zero.mp ((h p).trans (sub_self _))
  · intro h p
    exact (sub_eq_zero.mpr (congrFun h p)).trans (sub_self _).symm

theorem Rel.invariant (h : Rel b b u a) (r : X → G)
    (hr : ∀ x, r (u x) = r x + a x) : pull u (b - grad r) = b - grad r := by
  apply Rel.zero.mp
  have he := h.adjust r r
  rwa [show (fun x ↦ a x + r x - r (u x)) = 0 from funext fun x ↦
    sub_eq_zero.mpr ((add_comm _ _).trans (hr x).symm)] at he

theorem Primitive.compare {M : Type} [TopologicalSpace M] {ω : Two M G}
    {p : C(X,M)} {q : C(Y,M)} (hb : Primitive ω p b) (hc : Primitive ω q c)
    (f : C(X,Y)) (he : ∀ x, q (f x) = p x) : Closed (Cochains.pull f c - b) := by
  have h := hc.pull f
  rw [show q.comp f = p from ContinuousMap.ext he] at h
  exact h.sub hb

theorem Primitive.relate [SimplyConnectedSpace X] {M : Type} [TopologicalSpace M]
    {ω : Two M G} {p : C(X,M)} {q : C(Y,M)} (hb : Primitive ω p b) (hc : Primitive ω q c)
    (f : C(X,Y)) (he : ∀ x, q (f x) = p x) : ∃ a, Rel b c f a :=
  (hb.compare hc f he).exact

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.Rel.change
#print axioms S3xS3.Analysis.Cochains.Rel.invariant
#print axioms S3xS3.Analysis.Cochains.Primitive.relate
