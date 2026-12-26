module
public import Marking
import Mathlib.Tactic.FinCases

/-! Integral representatives of the sheets, and the signed generators of
the stabilizer. The sign of each unipotent is fixed before passing to PSL. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Decagon Decagon.Dessin SphereSixComplex.TriangleGroup UpperHalfPlane
open scoped MatrixGroups

def frameM (i : Dart) : Mat 2 2 :=
  let d := v i 0 * v (rot i) 1 - v i 1 * v (rot i) 0
  !![v i 0, d * v (rot i) 0; v i 1, d * v (rot i) 1]

def frame (i : Dart) : ModularMatrix :=
  ⟨frameM i,by rw [Matrix.det_fin_two]; exact (by decide +kernel :
    ∀ i, frameM i 0 0 * frameM i 1 1 - frameM i 0 1 * frameM i 1 0 = 1) i⟩

theorem frame_base : frame 6 = 1 := by apply Subtype.ext; change frameM 6 = 1; decide +kernel

def edge (i : Dart) : ModularMatrix :=
  ⟨across i,by rw [Matrix.det_fin_two]; exact (by decide +kernel :
    ∀ i, across i 0 0 * across i 1 1 - across i 0 1 * across i 1 0 = 1) i⟩

set_option maxHeartbeats 2000000 in
theorem frame_rot : ∀ i, frame i = frame (rot i) * modularOne ∨
    frame i = -(frame (rot i) * modularOne) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem frame_mate : ∀ i, edge i * frame i = frame (mate i) * modularTwo ∨
    edge i * frame i = -(frame (mate i) * modularTwo) := by decide +kernel

def generator (j : Fin 6) : ModularMatrix :=
  ⟨A j,by rw [Matrix.det_fin_two]; exact (by decide +kernel :
    ∀ i, A i 0 0 * A i 1 1 - A i 0 1 * A i 1 0 = 1) j⟩

def vertex : Fin 6 → Dart := Fin.lastCases 6 fixed
def width : Fin 6 → ℕ := Fin.lastCases 19 (fun _ => 1)
def cuspFrame (j : Fin 6) := frame (vertex j)

theorem width_pos : ∀ j, 0 < width j := by decide +kernel

theorem conjugate (j : Fin 6) :
    generator j * cuspFrame j = cuspFrame j * ModularGroup.T ^ (width j : ℤ) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow]
  exact (by decide +kernel : ∀ j, A j * frameM (vertex j) =
      frameM (vertex j) * !![1,(width j : ℤ); 0,1]) j

namespace Marking
variable (M : Marking)

def base := M.e 6

/-- Only the seven inner edges of the decagon are needed to propagate
the initial marking. In particular no cusp invariance is assumed. -/
theorem reps (i : Dart) : M.base.act (frame i) = M.e i := by
  let P (j) := M.base.act (frame j) = M.e j
  have hr (j) (h : P j) : P (rot j) := by
    unfold P at *
    rw [M.rotation,Sheet.rot,← h,← Sheet.act_mul]
    rcases frame_rot j with e|e
    · rw [e,mul_inv_cancel_right]
    · rw [e,neg_mul,mul_inv_cancel_right,Sheet.act_neg]
  have hm (j) (hj : edge j = 1) (h : P j) : P (mate j) := by
    unfold P at *
    rw [M.pair,Sheet.mate,← h,← Sheet.act_mul]
    have he := frame_mate j
    rw [hj,one_mul] at he
    rcases he with e|e
    · rw [e,mul_inv_cancel_right]
    · rw [e,neg_mul,mul_inv_cancel_right,Sheet.act_neg]
  have h6 : P 6 := by unfold P; rw [frame_base,Sheet.act_one]; rfl
  have h7 : P 7 := hr 6 h6
  have h5 : P 5 := hm 6 (by decide +kernel) h6
  have h8 : P 8 := hr 7 h7
  have h20 : P 20 := hm 7 (by decide +kernel) h7
  have h3 : P 3 := hr 5 h5
  have h9 : P 9 := hm 8 (by decide +kernel) h8
  have h18 : P 18 := hr 20 h20
  have h4 : P 4 := hr 3 h3
  have h2 : P 2 := hm 3 (by decide +kernel) h3
  have h10 : P 10 := hr 9 h9
  have h17 : P 17 := hm 4 (by decide +kernel) h4
  have h0 : P 0 := hr 2 h2
  have h11 : P 11 := hr 10 h10
  have h23 : P 23 := hm 10 (by decide +kernel) h10
  have h15 : P 15 := hr 17 h17
  have h12 : P 12 := hm 11 (by decide +kernel) h11
  have h21 : P 21 := hr 23 h23
  have h13 : P 13 := hr 12 h12
  have h1 : P 1 := hr 0 h0
  have h16 : P 16 := hr 15 h15
  have h19 : P 19 := hr 18 h18
  have h22 : P 22 := hr 21 h21
  have h14 : P 14 := hr 13 h13
  change P i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23

def index (j : Fin 6) : Fin 6 := Fin.lastCases 0 (fun i => (M.labels i).succ) j

theorem parameter (j : Fin 6) :
    (M.base.act (cuspFrame j)).Chart (width j) (Sheet.omitted (M.index j)) := by
  rw [cuspFrame,M.reps]
  cases j using Fin.lastCases with
  | last => exact M.broad 17
  | cast i =>
    simp only [width,index,vertex,Fin.lastCases_castSucc,Sheet.omitted,Fin.cons_succ]
    exact M.narrow i

theorem fixed_generator (j : Fin 6) : M.base.act (generator j) = M.base := by
  have h := (M.parameter j).fixed (width_pos j)
  rw [← Sheet.act_mul,← conjugate,Sheet.act_mul] at h
  exact ((M.base.act (generator j)).act_cancel (cuspFrame j)).symm.trans
    ((congrArg (fun F => F.act (cuspFrame j)⁻¹) h).trans (M.base.act_cancel _))

end Marking


/-- Use the lifts of trace two as generators, retaining the sign information
needed by the weight-three transformation and the integral lattice. -/
def Γ : Subgroup ModularMatrix := Subgroup.closure (Set.range generator)

theorem generator_mem (j) : generator j ∈ Γ := Subgroup.subset_closure ⟨j,rfl⟩

theorem edge_mem (i) : edge i ∈ Γ := by
  have hd : ∀ i, edge i = 1 ∨ ∃ j : Fin 5,
      edge i = generator j.castSucc ∨ edge i * generator j.castSucc = 1 := by
    decide +kernel
  rcases hd i with h|⟨j,h|h⟩
  · exact h.symm ▸ Γ.one_mem
  · exact h.symm ▸ generator_mem _
  · rw [eq_inv_of_mul_eq_one_left h]
    exact Γ.inv_mem (generator_mem _)

private def Reduces (g : ModularMatrix) : Prop :=
  ∀ i, ∃ (j : Dart) (h : ModularMatrix), h ∈ Γ ∧
    (frame i * g = h * frame j ∨ frame i * g = -(h * frame j))

private theorem Reduces.mul {g g' : ModularMatrix} (hg : Reduces g) (hg' : Reduces g') :
    Reduces (g*g') := by
  intro i
  obtain ⟨j,h,hh,hj⟩ := hg i
  obtain ⟨k,f,hf,hk⟩ := hg' j
  refine ⟨k,h*f,Γ.mul_mem hh hf,?_⟩
  rw [← mul_assoc,mul_assoc h f]
  rcases hj with hj|hj <;> rcases hk with hk|hk <;>
    simp only [hj,neg_mul,mul_assoc h,hk,mul_neg,neg_neg] <;> simp

private theorem rot_pos : Reduces modularOne := by
  intro i
  refine ⟨rot (rot i),1,Γ.one_mem,?_⟩
  have h := frame_rot (rot (rot i))
  rw [(rotations i).1] at h
  rw [one_mul]
  exact h.imp Eq.symm (fun he => by rw [he,neg_neg])

private theorem mate_pos : Reduces modularTwo := by
  intro i
  refine ⟨mate i,edge (mate i),edge_mem _,?_⟩
  have h := frame_mate (mate i)
  rw [(pairs i).1] at h
  exact h.imp Eq.symm (fun he => by rw [he,neg_neg])

private theorem reduces_all (g : ModularMatrix) : Reduces g := by
  have ha : Reduces modularOne⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (show modularOne * (modularOne * modularOne) = 1 by
      rw [← mul_assoc,← pow_two,← pow_succ,modularOne_pow_three])]
    exact rot_pos.mul rot_pos
  have hb : Reduces modularTwo⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (show modularTwo * (-modularTwo) = 1 by
      rw [mul_neg,Sheet.two_square,neg_neg])]
    intro i
    obtain ⟨j,h,hh,hj⟩ := mate_pos i
    refine ⟨j,h,hh,?_⟩
    rw [mul_neg]
    exact hj.symm.imp (fun he => by rw [he,neg_neg]) (congrArg Neg.neg)
  have h : g ∈ Subgroup.closure ({ModularGroup.S,ModularGroup.T} : Set ModularMatrix) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  suffices Reduces g ∧ Reduces g⁻¹ from this.1
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl|ht
    · exact ⟨mate_pos,hb⟩
    · obtain rfl : g = ModularGroup.T := ht
      rw [show ModularGroup.T = modularOne * modularTwo from by decide +kernel,mul_inv_rev]
      exact ⟨rot_pos.mul mate_pos,hb.mul ha⟩
  | one =>
    rw [inv_one]
    exact ⟨fun i => ⟨i,1,Γ.one_mem,Or.inl (by simp)⟩,fun i => ⟨i,1,Γ.one_mem,Or.inl (by simp)⟩⟩
  | mul x y _ _ hx hy =>
    rw [mul_inv_rev]
    exact ⟨hx.1.mul hy.1,hy.2.mul hx.2⟩
  | inv x _ hx => rw [inv_inv]; exact hx.symm

theorem factor (g : ModularMatrix) :
    ∃ (i : Dart) (h : ModularMatrix), h ∈ Γ ∧ (g = h * frame i ∨ g = -(h * frame i)) := by
  simpa only [frame_base,one_mul] using reduces_all g 6


namespace Marking
variable (M : Marking)

theorem invariant {g} (hg : g ∈ Γ) : M.base.act g = M.base := by
  induction hg using Subgroup.closure_induction with
  | mem _ hx => obtain ⟨j,rfl⟩ := hx; exact M.fixed_generator j
  | one => exact M.base.act_one
  | mul _ _ _ _ hx hy => rw [Sheet.act_mul,hx,hy]
  | inv x _ hx =>
    exact (congrArg (fun F => F.act x⁻¹) hx.symm).trans (M.base.act_cancel _)

theorem stabilizer (g : ModularMatrix) :
    M.base.act g = M.base ↔ g ∈ Γ ∨ -g ∈ Γ := by
  constructor
  · intro hg
    obtain ⟨i,h,hh,hi⟩ := factor g
    have hi' : M.e i = M.e 6 := by
      rcases hi with he|he <;>
        simpa only [he,Sheet.act_neg,Sheet.act_mul,M.invariant hh,M.reps] using! hg
    rw [M.e.injective hi',frame_base,mul_one] at hi
    rcases hi with he|he
    · exact .inl (he.symm ▸ hh)
    · right; rw [he,neg_neg]; exact hh
  · rintro (hg|hg)
    · exact M.invariant hg
    · simpa only [Sheet.act_neg] using M.invariant hg

theorem parameters (i : Dart) :
    ∃ n j, 0 < n ∧ (M.base.act (frame i)).Chart n (Sheet.omitted j) := by
  rw [M.reps]
  rcases all_darts i with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨19,0,by decide,M.broad a⟩
  · refine ⟨1,(M.labels a).succ,one_pos,?_⟩
    rw [Sheet.omitted,Fin.cons_succ]
    exact M.narrow a

end Marking

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Marking.parameter
#print axioms S3xS3.Analysis.factor
#print axioms S3xS3.Analysis.Marking.stabilizer
