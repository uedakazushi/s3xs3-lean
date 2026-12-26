module
public import CuspCaps

/-! The translated smooth fibre as a cap for a meridian with one period of winding. -/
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

def mid : Radius := ⟨S.ordinary.r,S.ordinary.pos⟩

def midBase : C(S.mid.logs,S.active) :=
  ⟨fun z ↦ ⟨S.ordinary.mark (E z.val),S.ordinary.mark_active z.property (E_ne _)⟩,
    (S.ordinary.mark_cont.comp_continuous (E_cont.comp continuous_subtype_val)
      (fun z ↦ z.property)).subtype_mk _⟩

def midLift : C(S.mid.Cylinder,S.Vectors) := S.midBase.prodMap (.id _)

def midMap := S.marked.comp S.midLift

def midPeriod (v : Vec 4) : C(S.mid.disk,W) :=
  ⟨fun q ↦ S.vector (S.ordinary.mark q.val).val v,(S.vector_cont v).comp
    (S.ordinary.mark_cont.comp_continuous continuous_subtype_val fun q ↦ q.property)⟩

def midShift : C(S.mid.logs,W) :=
  ⟨fun z ↦ S.ordinary.lifted z.val, S.ordinary.lifted_cont.comp_continuous
    continuous_subtype_val (fun z ↦ z.property)⟩

theorem midLift_turn (x) : S.midLift (S.mid.turn x) = S.midLift x := by
  refine Prod.ext (Subtype.ext ?_) rfl
  exact congrArg (fun q : S.mid.disk ↦ S.ordinary.mark q.val) (S.mid.q_wind x.1)

theorem midLift_vert (v) (x) : S.midLift (S.mid.vert (S.midPeriod v) x) =
    S.advance v (S.midLift x) := rfl

theorem midMap_vert (v) (x) : S.midMap (S.mid.vert (S.midPeriod v) x) = S.midMap x :=
  congrArg S.marked (S.midLift_vert v x) |>.trans (S.marked_advance v (S.midLift x))

theorem mid_jump (z) :
    S.midShift (S.mid.wind z) = S.midShift z + S.midPeriod e₂ (S.mid.q z) :=
  (S.ordinary.jump z.property).symm

theorem mid_caps : S.mid.Caps S.midMap S.midShift := by
  let D := S.ordinary
  let F (x : S.mid.Solid) := triple x.1.val x.2.1 x.2.2
  have hf : Continuous F := triple_cont (continuous_subtype_val.comp continuous_fst)
    continuous_snd.fst continuous_snd.snd
  have hd (x) : F x ∈ D.patch.domain := x.1.property
  refine ⟨⟨_,S.central.homeo.continuousOn.comp_continuous hf hd⟩,?_⟩
  intro x
  let u := x.1.val
  let w := x.2 - D.lifted u
  let y := S.mid.down S.midShift x
  have hu : E u ∈ D.dom := x.1.property
  change S.central.view (F y) = S.embed (S.raw (D.mark (E u)) x.2)
  rw [S.central.onLive _ (hd y) (E_ne u),D.mark_raw hu]
  apply congrArg S.embed
  change D.fibre (E u) (D.shift (E u) (Analysis.L (E u)) w) = D.fibre (E u) x.2
  obtain ⟨n,hn⟩ := E_eq.mp (E_L (E_ne u))
  rw [hn,D.shift_period hu]
  apply congrArg (D.fibre _)
  apply Prod.ext <;> simp [w,Ordinary.lifted,Ordinary.shift]

namespace RadialPrimitive
variable {S} {ω : Two S.Model G} (P : S.RadialPrimitive ω)

def middle := pull S.midLift P.b

theorem mid_pull : pull S.mid.turn P.middle = P.middle := by
  change pull (S.midLift.comp S.mid.turn) P.b = _
  rw [show S.midLift.comp S.mid.turn = S.midLift from ContinuousMap.ext S.midLift_turn]
  rfl

theorem mid_vertical (hω : Solvable ω) (v w) :
    Flux P.middle (S.mid.vert (S.midPeriod v)) (S.mid.vert (S.midPeriod w)) 0 := by
  have hb := P.main.pull S.midLift
  obtain ⟨k,hk⟩ := hb.flux (S.midMap_vert v) (S.midMap_vert w) (S.mid.vert_comm _ _)
  let z := Classical.arbitrary S.mid.logs
  let t := S.midBase z
  have h : Rel (P.fibre t) P.middle (S.mid.insert z) 0 := Rel.zero.mpr rfl
  have hw : Flux (P.fibre t) (S.translation t v) (S.translation t w) k :=
    hk.pull h (fun _ ↦ rfl) (fun _ ↦ rfl) (S.trans_comm _ _ _)
  have he := hw.unique (P.flux _ _ _)
  rw [P.vertical_zero hω] at he
  exact he ▸ hk

theorem mid_mixed (hω : Solvable ω) (v) :
    Flux P.middle S.mid.turn (S.mid.vert (S.midPeriod v)) 0 := by
  let _ := S.model_hausdorff
  have hb : Primitive ω S.midMap P.middle := P.main.pull _
  have ht (x) : S.midMap (S.mid.turn x) = S.midMap x := congrArg S.marked (S.midLift_turn x)
  obtain ⟨k,hk⟩ := hb.flux ht (S.midMap_vert v) (fun x ↦ (S.mid.vert_turn _ x).symm)
  have he := ((P.mid_vertical hω e₂ v).comp hk (fun x ↦ (S.mid.vert_turn _ x).symm)).unique
    (S.mid_caps.second hω hb (S.midMap_vert v) S.mid_jump)
  rw [zero_add] at he
  exact he ▸ hk

theorem mid_integral (hω : Solvable ω) (v : Vec 4) :
    ∃ a, Rel P.middle P.middle (S.mid.vert (S.midPeriod v)) a ∧
      ∀ x, a (S.mid.turn x) = a x := by
  have h := P.mid_mixed hω v
  obtain ⟨_,a,_,ha,_⟩ := id h
  refine ⟨a,ha,fun x ↦ ?_⟩
  have he := h.eval (Rel.zero.mpr P.mid_pull) ha x
  simp only [Pi.zero_apply,add_zero,zero_add,sub_eq_zero] at he
  exact he.symm

end RadialPrimitive

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.mid_caps
#print axioms S3xS3.Analysis.Six.RadialPrimitive.mid_mixed
#print axioms S3xS3.Analysis.Six.RadialPrimitive.mid_integral
