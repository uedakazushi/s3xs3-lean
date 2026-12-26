module
public import EdgeTurns

/-! Local primitives at a normal crossing using the two coordinate discs. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Radius
local notation "I" => unitInterval
local notation "W" => ℂ × ℂ
variable {M Y Z G : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup G] [T2Space M] {R : Radius} {ω : Two M G}
  {P : Set M} {B : One M G}

variable (R)

def cross : Set ComplexModel := node ⁻¹' R.disk

theorem cross_open : IsOpen R.cross := Metric.isOpen_ball.preimage node_cont

instance cross_contractible : ContractibleSpace R.cross := by
  have h : StarConvex ℝ (0 : ComplexModel) R.cross := by
    intro y hy a b ha hb he
    rw [smul_zero,zero_add]
    let t : I := ⟨b,hb,by linarith⟩
    have hs : node (b • y) = (t.val : ℂ) * ((t.val : ℂ) * node y) := by
      change (b • y 0) * (b • y 1) = (b : ℂ) * (b * (y 0 * y 1))
      rw [Complex.real_smul,Complex.real_smul]
      ring
    change node _ ∈ R.disk
    rw [hs]
    exact contract_ball (contract_ball hy t) t
  apply h.contractibleSpace
  refine ⟨0,?_⟩
  change node 0 ∈ R.disk
  rw [show node 0 = 0 from zero_mul _]
  exact R.center

def splitNode (z : R.Cylinder) := triple (E z.2.1) (E (z.1.val-z.2.1)) z.2.2

theorem node_splitNode (z) : node (R.splitNode z) = E z.1.val := by
  change E z.2.1 * E (z.1.val-z.2.1) = _
  rw [← E_add,add_sub_cancel]

def unroll : C(R.Cylinder,R.cross) := by
  have hm (z) : R.splitNode z ∈ R.cross := by
    change node (R.splitNode z) ∈ R.disk
    rw [R.node_splitNode]; exact z.1.property
  have hh : Continuous (fun z : R.Cylinder ↦ z.2.1) := by fun_prop
  exact ⟨fun z ↦ ⟨_,hm z⟩,(triple_cont (E_cont.comp hh)
    (E_cont.comp ((continuous_subtype_val.comp continuous_fst).sub hh))
    (continuous_snd.comp continuous_snd)).subtype_mk _⟩

def roll : C(R.Cylinder,R.Cylinder) :=
  R.turn.comp (R.vert (.const _ (1,0)))

theorem unroll_turn (z) : R.unroll (R.turn z) = R.unroll z := by
  refine Subtype.ext (triple_ext rfl ?_ rfl)
  change E (z.1.val+1-z.2.1) = E (z.1.val-z.2.1)
  rw [add_sub_right_comm,E_add,E_one,mul_one]

theorem unroll_roll (z) : R.unroll (R.roll z) = R.unroll z := by
  refine Subtype.ext (triple_ext ?_ ?_ ?_)
  · change E (z.2.1+1) = E z.2.1
    rw [E_add,E_one,mul_one]
  · change E (z.1.val+1-(z.2.1+1)) = E (z.1.val-z.2.1)
    rw [add_sub_add_right_eq_sub]
  · exact add_zero _

theorem unroll_lift (p : C(I,R.cross)) (hp : ∀ t, node (p t).val ≠ 0) :
    ∃ q, R.unroll.comp q = p := by
  let _ := contract_I
  let _ : LocallyPathConnectedSpace I :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have hv := continuous_subtype_val.comp p.continuous
  obtain ⟨u,hu⟩ := R.lift ⟨_,node_cont.comp hv⟩ (fun t ↦ (p t).property) hp
  obtain ⟨v,hv'⟩ := log_lift ⟨_,(ev_cont 0).comp hv⟩ (fun t ↦ (node_ne (hp t)).1)
  refine ⟨u.prodMk (v.prodMk ⟨_,(ev_cont 2).comp hv⟩),ContinuousMap.ext fun t ↦
    Subtype.ext (triple_ext (hv' t) ?_ rfl)⟩
  change E ((u t).val - v t) = (p t).val 1
  rw [E_sub,hu,hv']
  exact mul_div_cancel_left₀ _ (node_ne (hp t)).1

theorem through_unroll (a : R.Cylinder → G) (ht : ∀ z, a (R.turn z) = a z)
    (hr : ∀ z, a (R.roll z) = a z) :
    ∃ A : R.cross → G, ∀ z, A (R.unroll z) = a z := by
  have hs (z : R.logs) (v w : ℂ) : a (z,v+1,w) = a (z,v,w) := by
    have he : a (R.wind z,v+1,w+0) = a (z,v,w) := hr (z,v,w)
    rw [add_zero] at he
    exact (ht (z,v+1,w)).symm.trans he
  have hi (z : R.logs) (v w : ℂ) (n : ℤ) : a (z,v+n,w) = a (z,v,w) := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [Int.cast_add,Int.cast_one,← add_assoc,hs,ih]
    | pred n ih => rw [Int.cast_sub,Int.cast_one,← add_sub_assoc,← hs _ (v+_ - 1),
        sub_add_cancel,ih]
  choose d hd using fun w : W ↦ R.through_q (fun t ↦ a (t,w)) (fun t ↦ ht (t,w))
  refine ⟨fun x ↦ d (L (x.val 0),x.val 2) (node x.val),fun z ↦ ?_⟩
  change d (L (E z.2.1),z.2.2) (node (R.splitNode z)) = a z
  rw [R.node_splitNode,hd]
  obtain ⟨n,hn⟩ := E_eq.mp (E_L (E_ne z.2.1))
  rw [hn,hi]


def rightAxis : C(R.disk,R.cross) := by
  have h (q : R.disk) : triple 1 q.val 0 ∈ R.cross := by
    change 1 * q.val ∈ R.disk
    rw [one_mul]; exact q.property
  exact ⟨fun q ↦ ⟨_,h q⟩,(triple_cont continuous_const continuous_subtype_val
    continuous_const).subtype_mk _⟩

def leftAxis : C(R.disk,R.cross) := by
  have h (q : R.disk) : triple q.val 1 0 ∈ R.cross := by
    change q.val * 1 ∈ R.disk
    rw [mul_one]; exact q.property
  exact ⟨fun q ↦ ⟨_,h q⟩,(triple_cont continuous_subtype_val continuous_const
    continuous_const).subtype_mk _⟩

def diagonalSpine : C(R.logs,R.Cylinder) :=
  R.spine ⟨fun z ↦ (z.val,0),continuous_subtype_val.prodMk continuous_const⟩

theorem unroll_right (z) : R.unroll (R.spine 0 z) = R.rightAxis (R.q z) := by
  apply Subtype.ext
  change triple (E 0) (E (z.val-0)) 0 = triple 1 (E z.val) 0
  rw [E_zero,sub_zero]

theorem unroll_left (z) : R.unroll (R.diagonalSpine z) = R.leftAxis (R.q z) := by
  apply Subtype.ext
  change triple (E z.val) (E (z.val-z.val)) 0 = triple (E z.val) 1 0
  rw [sub_self,E_zero]

theorem diagonalSpine_wind (z) : R.diagonalSpine (R.wind z) = R.roll (R.diagonalSpine z) := by
  exact Prod.ext rfl (Prod.ext rfl (add_zero _).symm)

variable {R}

theorem node_along {f : C(R.cross,M)} (hp : ∀ y, f y ∈ P ↔ node y.val ≠ 0)
    (hω : Solvable ω) (hb : OnSet ω B P) {p r : C(R.logs,M)}
    (h : R.Matches ω B p) (h' : R.Matches ω B r)
    (hf : ∀ z, p z = f (R.rightAxis (R.q z))) (hf' : ∀ z, r z = f (R.leftAxis (R.q z))) :
    Along P ω B f := by
  obtain ⟨c,hc⟩ := hω _ f
  have hn (z) : f (R.unroll z) ∈ P :=
    (hp _).mpr (show node (R.splitNode z) ≠ 0 by rw [R.node_splitNode]; exact E_ne _)
  apply Along.of_lift (H := R.unroll) hb hc hn
    (fun g hg ↦ R.unroll_lift g (fun t ↦ (hp _).mp (hg t)))
  intro a ha
  exact R.through_unroll a (h.turn hc ha R.turn R.unroll_turn (R.spine 0) R.rightAxis
    R.unroll_right (fun _ ↦ rfl) (fun z ↦ by rw [R.unroll_right,hf]))
    (h'.turn hc ha R.roll R.unroll_roll R.diagonalSpine R.leftAxis R.unroll_left
      R.diagonalSpine_wind (fun z ↦ by rw [R.unroll_left,hf']))

end Radius

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Radius.cross_contractible
#print axioms S3xS3.Analysis.Radius.unroll_lift
#print axioms S3xS3.Analysis.Radius.through_unroll
#print axioms S3xS3.Analysis.Radius.node_along
