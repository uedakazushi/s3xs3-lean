module
public import LatticeSplitting
public import S3xS3.Decagon.DualCycles

/-! Defects of a period splitting along the six based generators. -/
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

set_option maxHeartbeats 1000000 in
theorem gen_product : gen 0 * gen 1 * gen 2 * gen 3 * gen 4 * gen 5 = 1 := by
  apply Subtype.ext
  change generator 0 * generator 1 * generator 2 * generator 3 * generator 4 * generator 5 = 1
  decide +kernel

namespace RadialPrimitive.Splitting
variable {S} {ω : Two S.Model G} {P : S.RadialPrimitive ω} (L : P.Splitting)

theorem zero (x) : L.a 0 x = 0 := by
  have h := L.add 0 0 x
  rw [zero_add, S.advance_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

def defect (i : Fin 6) (v : Vec 4) (x : S.Vectors) :=
  L.a (B i *ᵥ v) (S.act (gen i) x) - L.a v x

theorem defect_const (i v x y) : L.defect i v x = L.defect i v y := by
  have hf : Cochains.Rel P.b P.b (S.act (gen i)) 0 := Cochains.Rel.zero.mpr (P.invariant _)
  have h := hf.change (L.rel (B i *ᵥ v)) (S.act_advance i v)
  simp only [Pi.zero_apply,zero_add,sub_zero] at h
  exact h.diff (L.rel v) x y

theorem defect_add (i v w x) : L.defect i (v+w) x = L.defect i v x + L.defect i w x := by
  rw [L.defect_const i w x (S.advance v x)]
  unfold defect
  rw [mulVec_add,L.add,L.add,S.act_advance]
  abel

def error (i : Fin 6) : Vec 4 →+ G :=
  AddMonoidHom.mk' (fun v ↦ L.defect i v (Classical.arbitrary S.Vectors))
    (fun v w ↦ L.defect_add i v w _)

theorem error_eq (i v x) :
    L.error i v = L.a (B i *ᵥ v) (S.act (gen i) x) - L.a v x :=
  L.defect_const i v _ _

theorem local_zero (hω : Solvable ω) (i v) (hv : B i *ᵥ v = v) : L.error i v = 0 := by
  have hd := local_fixed.mp hv
  let T := (S.rad i).vert (S.fixedPeriod i v)
  let a := fun x ↦ L.a v (S.cuspLift i x)
  have hr : Cochains.Rel (P.cusp i) (P.cusp i) T a := by
    intro p
    have h := L.rel v ((S.cuspLift i).comp p)
    have he : (S.advance v).comp ((S.cuspLift i).comp p) =
        (S.cuspLift i).comp (T.comp p) :=
      ContinuousMap.ext (fun t ↦ (S.cuspLift_vert i v hd (p t)).symm)
    rw [he] at h
    exact h
  let x := Classical.arbitrary (S.rad i).Cylinder
  have h := (P.mixed_zero hω i v hd).eval (Cochains.Rel.zero.mpr (P.cusp_turn i)) hr x
  simp only [Pi.zero_apply,add_zero,zero_add,sub_eq_zero] at h
  rw [L.error_eq i v (S.cuspLift i x),hv,← S.cuspLift_turn]
  exact sub_eq_zero.mpr h.symm

theorem sweep_zero (v : Vec 4) : ∑ i, L.error i (sweep v i) = 0 := by
  let x := Classical.arbitrary S.Vectors
  let y₅ := S.act (gen 5) x
  let y₄ := S.act (gen 4) y₅
  let y₃ := S.act (gen 3) y₄
  let y₂ := S.act (gen 2) y₃
  let y₁ := S.act (gen 1) y₂
  have hx : S.act (gen 0) y₁ = x := by
    unfold y₁ y₂ y₃ y₄ y₅
    rw [← S.act_mul,← S.act_mul,← S.act_mul,← S.act_mul,← S.act_mul,gen_product,S.act_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change L.error 0 (sweep v 0) + (L.error 1 (sweep v 1) + (L.error 2 (sweep v 2) +
    (L.error 3 (sweep v 3) + (L.error 4 (sweep v 4) + L.error 5 (sweep v 5))))) = 0
  rw [L.error_eq 0 _ y₁,L.error_eq 1 _ y₂,L.error_eq 2 _ y₃,L.error_eq 3 _ y₄,
    L.error_eq 4 _ y₅,L.error_eq 5 _ x,hx]
  simp [sweep,Decagon.transport,mulVec_mulVec,← Matrix.mul_assoc,product_eq_one]
  unfold y₁ y₂ y₃ y₄ y₅
  abel


def subtract (r : Vec 4 →+ G) : P.Splitting where
  a v x := L.a v x + -r v
  rel v := (L.rel v).offset (-r v)
  add v w x := by
    rw [L.add,map_add]
    abel

include L in
theorem correct (hω : Solvable ω) :
    ∃ K : P.Splitting, ∀ i v x, K.a (B i *ᵥ v) (S.act (gen i) x) = K.a v x := by
  obtain ⟨r,hr⟩ := solve_errors L.error (L.local_zero hω) L.sweep_zero
  refine ⟨L.subtract r,fun i v x ↦ ?_⟩
  have he := (hr i v).trans (L.error_eq i v x)
  change L.a _ _ + -r _ = L.a _ _ + -r _
  rw [← sub_eq_add_neg,← sub_eq_add_neg]
  rw [sub_eq_iff_eq_add.mp he]
  abel

/-- Equivariance under changes of marking, avoiding any extra choice of
matrix representatives for a general element of the subgroup. -/
def Equivariant : Prop := ∀ (g : Γ) (v w : Vec 4),
  (∀ x, S.act g (S.advance v x) = S.advance w (S.act g x)) →
    ∀ x, L.a w (S.act g x) = L.a v x

theorem of_generators (h : ∀ i v x, L.a (B i *ᵥ v) (S.act (gen i) x) = L.a v x) :
    L.Equivariant := by
  rintro ⟨g,hg⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    intro v w hw x
    have he := S.advance_cancel (S.act (gen i) x) ((hw x).symm.trans (S.act_advance i v x))
    rw [he]
    exact h _ _ _
  | one =>
    intro v w hw x
    change L.a w (S.act 1 x) = _
    have he : S.act 1 (S.advance v x) = S.advance w (S.act 1 x) := hw x
    rw [S.act_one,S.act_one] at he
    rw [S.act_one,S.advance_cancel x he]
  | mul g k hg hk h₁ h₂ =>
    intro v w hw x
    let a : Γ := ⟨g,hg⟩
    let b : Γ := ⟨k,hk⟩
    obtain ⟨t,ht⟩ := S.relabel b v
    have hu (y) : S.act a (S.advance t y) = S.advance w (S.act a y) := by
      have he : S.act (a*b) (S.advance v (S.act b⁻¹ y)) =
          S.advance w (S.act (a*b) (S.act b⁻¹ y)) := hw _
      rw [S.act_mul,S.act_mul a b,ht,← S.act_mul b b⁻¹,mul_inv_cancel,S.act_one] at he
      exact he
    change L.a w (S.act (a*b) x) = _
    rw [S.act_mul]
    exact (h₁ t w hu (S.act b x)).trans (h₂ v t ht x)
  | inv g hg ih =>
    intro v w hw x
    let a : Γ := ⟨g,hg⟩
    have ht (y) : S.act a (S.advance w y) = S.advance v (S.act a y) := by
      have he : S.act a⁻¹ (S.advance v (S.act a y)) = S.advance w (S.act a⁻¹ (S.act a y)) := hw _
      rw [← S.act_mul, inv_mul_cancel, S.act_one] at he
      rw [← he,← S.act_mul,mul_inv_cancel,S.act_one]
    have he : L.a v (S.act a (S.act a⁻¹ x)) = L.a w (S.act a⁻¹ x) := ih w v ht _
    rw [← S.act_mul,mul_inv_cancel,S.act_one] at he
    exact he.symm

theorem equivariant_exists (P : S.RadialPrimitive ω) (hω : Solvable ω) :
    ∃ K : P.Splitting, K.Equivariant := by
  obtain ⟨K,hK⟩ := (P.splitting hω).correct hω
  exact ⟨K,K.of_generators hK⟩

end RadialPrimitive.Splitting

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.gen_product
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.local_zero
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.sweep_zero
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.equivariant_exists
