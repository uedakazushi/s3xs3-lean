module
public import PeriodPrimitive

/-! A splitting over the free period lattice by commuting lifts of the four basis vectors. -/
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

namespace RadialPrimitive
variable {S} {ω : Two S.Model G} (P : S.RadialPrimitive ω) (hω : Solvable ω)

/-- A lattice translation together with a lift to the extension defined by the primitive. -/
@[ext] structure PeriodLift (_h : Solvable ω) where
  v : Vec 4
  a : S.Vectors → G
  rel : Rel P.b P.b (S.advance v) a

namespace PeriodLift
variable {P hω}

instance : Zero (P.PeriodLift hω) where
  zero := ⟨0,0,Rel.zero.mpr (by
    rw [show S.advance 0 = ContinuousMap.id _ from ContinuousMap.ext S.advance_zero]; rfl)⟩

instance : Add (P.PeriodLift hω) where
  add u v := ⟨u.v + v.v,fun x ↦ u.a x + v.a (S.advance u.v x),by
    rw [show S.advance (u.v+v.v) = (S.advance v.v).comp (S.advance u.v)
      from ContinuousMap.ext (S.advance_add _ _)]
    exact v.rel.comp u.rel⟩

theorem cancel (x) (v : Vec 4) : S.advance v (S.advance (-v) x) = x := by
  rw [← S.advance_add,neg_add_cancel,S.advance_zero]

instance : Neg (P.PeriodLift hω) where
  neg u := ⟨-u.v, fun x ↦ -u.a (S.advance (-u.v) x), by
    intro p
    have h := u.rel ((S.advance (-u.v)).comp p)
    rw [show (S.advance u.v).comp ((S.advance (-u.v)).comp p) = p from
      ContinuousMap.ext fun _ ↦ cancel _ _] at h
    rw [← neg_sub, h]
    simp only [ContinuousMap.comp_apply]
    abel⟩

theorem commute_a (u v : P.PeriodLift hω) (x : S.Vectors) :
    u.a x + v.a (S.advance u.v x) = v.a x + u.a (S.advance v.v x) := by
  have hv : Rel (P.fibre x.1) (P.fibre x.1) (S.translation x.1 v.v)
      (fun w ↦ v.a (x.1,w)) := fun p ↦ v.rel ((S.markAt x.1).comp p)
  have hu : Rel (P.fibre x.1) (P.fibre x.1) (S.translation x.1 u.v)
      (fun w ↦ u.a (x.1,w)) := fun p ↦ u.rel ((S.markAt x.1).comp p)
  exact sub_eq_zero.mp (((P.flux _ _ _).eval hv hu x.2).trans (P.vertical_zero hω _ _ _))

instance : AddCommGroup (P.PeriodLift hω) where
  add_assoc u v w := by
    refine PeriodLift.ext (add_assoc _ _ _) ?_
    funext x
    change u.a x + v.a (S.advance u.v x) + w.a (S.advance (u.v+v.v) x) =
      u.a x + (v.a (S.advance u.v x) + w.a (S.advance v.v (S.advance u.v x)))
    rw [S.advance_add,add_assoc]
  zero_add u := by
    refine PeriodLift.ext (zero_add _) ?_
    funext x
    change 0 + u.a (S.advance 0 x) = u.a x
    rw [zero_add,S.advance_zero]
  add_zero u := by
    refine PeriodLift.ext (add_zero _) ?_
    funext x
    exact add_zero _
  neg_add_cancel u := by
    refine PeriodLift.ext (neg_add_cancel _) ?_
    funext x
    exact neg_add_cancel _
  add_comm u v := PeriodLift.ext (add_comm _ _) (funext (commute_a u v))
  nsmul := nsmulRec
  zsmul := zsmulRec

variable (P hω)

def proj : P.PeriodLift hω →+ Vec 4 where
  toFun u := u.v
  map_zero' := rfl
  map_add' _ _ := rfl

def basisLift (i : Fin 4) : P.PeriodLift hω :=
  ⟨unitVec i,(P.integrated hω _).choose,(P.integrated hω _).choose_spec⟩

def liftAll : Vec 4 →+ P.PeriodLift hω := sumWith (basisLift P hω)

theorem liftAll_v (v : Vec 4) : (liftAll P hω v).v = v := by
  apply on_units (f := (proj P hω).comp (liftAll P hω)) (g := id)
    (map_add _) (fun _ _ ↦ rfl) _ v
  intro i
  rw [AddMonoidHom.comp_apply,liftAll,sumWith_unit]
  rfl

end PeriodLift

structure Splitting where
  a : Vec 4 → S.Vectors → G
  rel : ∀ v, Rel P.b P.b (S.advance v) (a v)
  add : ∀ v w x, a (v+w) x = a v x + a w (S.advance v x)

def splitting : P.Splitting where
  a v := (PeriodLift.liftAll P hω v).a
  rel v := by
    have h := (PeriodLift.liftAll P hω v).rel
    rwa [PeriodLift.liftAll_v] at h
  add v w x := by
    rw [map_add]
    change _ + (PeriodLift.liftAll P hω w).a (S.advance (PeriodLift.liftAll P hω v).v x) = _
    rw [PeriodLift.liftAll_v]

end RadialPrimitive

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.RadialPrimitive.PeriodLift.commute_a
#print axioms S3xS3.Analysis.Six.RadialPrimitive.PeriodLift.liftAll_v
#print axioms S3xS3.Analysis.Six.RadialPrimitive.splitting
