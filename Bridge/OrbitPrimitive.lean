module
public import PeriodErrors

/-! Normalize at the zero section and descend the primitive along entire path orbits. -/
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

theorem marked_eq {x y : S.Vectors} (h : S.marked x = S.marked y) :
    S.regularPoint x = S.regularPoint y :=
  S.embed_inj (show S.regularPoint x ∈ S.coreSet from x.1.property)
    (show S.regularPoint y ∈ S.coreSet from y.1.property) h

def representative (x : S.Vectors) :=
  Function.invFun S.regularPoint (S.regularPoint x)

theorem representative_eq (x) : S.regularPoint (S.representative x) = S.regularPoint x :=
  Function.invFun_eq ⟨x,rfl⟩

theorem representative_move (x : S.Vectors) :
    ∃ (g : Γ) (v : Vec 4), x = S.advance v (S.act g (S.representative x)) :=
  S.regularPoint_eq (S.representative_eq x).symm

namespace RadialPrimitive.Splitting
variable {S} {ω : Two S.Model G} {P : S.RadialPrimitive ω} (K : P.Splitting)

def rawPotential (x : S.Vectors) : G :=
  let g := (S.representative_move x).choose
  let v := (S.representative_move x).choose_spec.choose
  K.a v (S.act g (S.representative x))

theorem potential_eq {x} (g : Γ) (v : Vec 4)
    (hx : x = S.advance v (S.act g (S.representative x))) :
    K.rawPotential x = K.a v (S.act g (S.representative x)) := by
  let k := (S.representative_move x).choose
  let w := (S.representative_move x).choose_spec.choose
  have he : S.advance w (S.act k (S.representative x)) =
      S.advance v (S.act g (S.representative x)) :=
    (S.representative_move x).choose_spec.choose_spec.symm.trans hx
  have hk := S.act_cancel k g (S.representative x).1 (congrArg Prod.fst he)
  rw [hk] at he
  change K.a w (S.act k (S.representative x)) = _
  rw [hk,S.advance_cancel _ he]

theorem rawPotential_advance (v) (x) :
    K.rawPotential (S.advance v x) = K.rawPotential x + K.a v x := by
  obtain ⟨g,w,hw⟩ := S.representative_move x
  have hr : S.representative (S.advance v x) = S.representative x :=
    congrArg (Function.invFun S.regularPoint) (S.regularPoint_advance v x)
  have he : S.advance v x =
      S.advance (w+v) (S.act g (S.representative (S.advance v x))) := by
    rw [hr,S.advance_add,← hw]
  rw [K.potential_eq g (w+v) he,K.potential_eq g w hw,hr,K.add,← hw]

theorem rawPotential_act (hk : K.Equivariant) (g) (x) :
    K.rawPotential (S.act g x) = K.rawPotential x := by
  obtain ⟨h,v,hv⟩ := S.representative_move x
  obtain ⟨w,hw⟩ := S.relabel g v
  have hr : S.representative (S.act g x) = S.representative x :=
    congrArg (Function.invFun S.regularPoint) (S.regularPoint_act g x)
  have he : S.act g x =
      S.advance w (S.act (g*h) (S.representative (S.act g x))) := by
    rw [hr,S.act_mul,← hw,← hv]
  rw [K.potential_eq (g*h) w he,K.potential_eq h v hv,hr,S.act_mul,hk g v w hw]

def potential (x : S.Vectors) : G :=
  K.rawPotential x - K.rawPotential (S.zeroMark x.1)

theorem potential_zero (z) : K.potential (S.zeroMark z) = 0 := sub_self _

theorem potential_advance (v x) :
    K.potential (S.advance v x) = K.potential x + K.a v x := by
  unfold potential
  rw [K.rawPotential_advance]
  change _ - K.rawPotential (S.zeroMark x.1) = _
  abel

theorem potential_act (hk : K.Equivariant) (g x) :
    K.potential (S.act g x) = K.potential x := by
  unfold potential
  rw [K.rawPotential_act hk,show S.zeroMark (S.act g x).1 = S.act g (S.zeroMark x.1)
    from (S.act_zero g _).symm,K.rawPotential_act hk]

def corrected := P.b - grad K.potential

theorem corrected_primitive : Primitive ω S.marked K.corrected := P.main.adjust _

theorem corrected_zero : pull S.zeroMark K.corrected = pull S.toPlane P.plane := by
  rw [← P.atZero]
  funext p
  change P.b _ - (K.potential (S.zeroMark (p 1)) - K.potential (S.zeroMark (p 0))) =
    P.b (S.zeroMark.comp p)
  rw [K.potential_zero,K.potential_zero,sub_self,sub_zero]

theorem corrected_advance (v) : pull (S.advance v) K.corrected = K.corrected :=
  (K.rel v).invariant K.potential (K.potential_advance v)

theorem corrected_act (hk : K.Equivariant) (g) :
    pull (S.act g) K.corrected = K.corrected := by
  have h : Cochains.Rel P.b P.b (S.act g) 0 := Cochains.Rel.zero.mpr (P.invariant _)
  exact h.invariant K.potential (fun x ↦ (K.potential_act hk g x).trans (add_zero _).symm)

theorem independent (hk : K.Equivariant) (p q : C(I,S.Vectors))
    (he : ∀ t, S.marked (p t) = S.marked (q t)) : K.corrected p = K.corrected q := by
  obtain ⟨g,v,hg⟩ := S.regularPoint_eq (S.marked_eq (he 0))
  have hp : p = (S.advance v).comp ((S.act g).comp q) := by
    apply S.unique_lift _ 0 hg
    intro t
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,S.regularPoint_advance,
      S.regularPoint_act]
    exact S.marked_eq (he t)
  rw [hp]
  exact (congrFun (K.corrected_advance v) ((S.act g).comp q)).trans
    (congrFun (K.corrected_act hk g) q)

end RadialPrimitive.Splitting

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.corrected_primitive
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.corrected_zero
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.independent
