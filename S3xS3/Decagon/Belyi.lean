module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree

/-!
# The normalized modular function for the Schütt–Top model

The polynomials are scaled to remove fractions from the model of
Schütt–Top (arXiv:math/0510063, Proposition 1.1).  The affine map below
has no value prescribed at infinity. All statements about its values and
derivative exclude poles.
-/

@[expose] public section
noncomputable section
namespace S3xS3.Decagon.Belyi
open Polynomial

def A : ℂ[X] :=
  X^8 + 6*X^7 + 21*X^6 + 50*X^5 + 86*X^4 + 114*X^3 + 109*X^2 + 74*X + 28

def B : ℂ[X] :=
  2*X^12 + 18*X^11 + 90*X^10 + 312*X^9 + 816*X^8 + 1692*X^7 +
  2832*X^6 + 3864*X^5 + 4272*X^4 + 3746*X^3 + 2517*X^2 + 1167*X + 299

def D : ℂ[X] := 4*X^5 + 15*X^4 + 38*X^3 + 61*X^2 + 62*X + 59

set_option maxHeartbeats 2000000 in
theorem discriminant : 4*A^3 - B^2 = -27*D := by
  unfold A B D
  ring

set_option maxHeartbeats 2000000 in
theorem wronskian : 3*derivative A*B - 2*A*derivative B = 1026 := by
  norm_num [A, B, derivative_mul, derivative_pow, C_ofNat]
  ring

def P : ℂ[X] := 4*A^3
def Q : ℂ[X] := -27*D

theorem denominator : Q = P - B^2 := discriminant.symm

theorem numerator_derivative :
    derivative P * Q - P * derivative Q = -4104 * A^2 * B := by
  rw [denominator]
  unfold P
  norm_num [derivative_mul, derivative_pow, C_ofNat]
  linear_combination -4 * A^2 * B * wronskian

theorem disc_eval (z : ℂ) : 4*A.eval z^3 - B.eval z^2 = -27*D.eval z := by
  simpa using congrArg (eval z) discriminant

theorem wronskian_eval (z : ℂ) :
    3*(derivative A).eval z * B.eval z - 2*A.eval z * (derivative B).eval z = 1026 := by
  simpa using congrArg (eval z) wronskian

theorem critical_eval (z : ℂ) :
    (derivative P).eval z * Q.eval z - P.eval z * (derivative Q).eval z =
      -4104 * A.eval z^2 * B.eval z := by
  simpa using congrArg (eval z) numerator_derivative

theorem simple_A {z : ℂ} (h : A.eval z = 0) :
    (derivative A).eval z ≠ 0 ∧ B.eval z ≠ 0 ∧ D.eval z ≠ 0 := by
  have hw := wronskian_eval z
  have hb : B.eval z ≠ 0 := by
    intro he
    norm_num [he, h] at hw
  refine ⟨?_, hb, ?_⟩
  · intro he
    norm_num [he, h] at hw
  · intro he
    have hd := disc_eval z
    simp [h, he, hb] at hd

theorem simple_B {z : ℂ} (h : B.eval z = 0) :
    (derivative B).eval z ≠ 0 ∧ A.eval z ≠ 0 ∧ D.eval z ≠ 0 := by
  have ha : A.eval z ≠ 0 := fun he => (simple_A he).2.1 h
  refine ⟨?_, ha, ?_⟩
  · intro he
    have hw := wronskian_eval z
    norm_num [he, h] at hw
  · intro he
    have hd := disc_eval z
    simp [h, he, ha] at hd

theorem simple_D {z : ℂ} (h : D.eval z = 0) :
    (derivative D).eval z ≠ 0 ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0 := by
  have ha : A.eval z ≠ 0 := fun he => (simple_A he).2.2 h
  have hb : B.eval z ≠ 0 := fun he => (simple_B he).2.2 h
  refine ⟨?_, ha, hb⟩
  intro he
  have hc := critical_eval z
  simp [Q, derivative_mul, he, h, ha, hb] at hc

def J (z : ℂ) : ℂ := P.eval z / Q.eval z

theorem Q_ne {z : ℂ} (h : D.eval z ≠ 0) : Q.eval z ≠ 0 := by
  simp [Q, h]

theorem J_deriv {z : ℂ} (h : D.eval z ≠ 0) :
    HasDerivAt J ((-4104 * A.eval z ^ 2 * B.eval z) / Q.eval z ^ 2) z := by
  rw [← critical_eval z]
  exact (P.hasDerivAt z).div (Q.hasDerivAt z) (Q_ne h)

theorem critical_iff {z : ℂ} (h : D.eval z ≠ 0) :
    deriv J z = 0 ↔ A.eval z = 0 ∨ B.eval z = 0 := by
  rw [(J_deriv h).deriv]
  simp [Q_ne h]

theorem zero_iff {z : ℂ} (h : D.eval z ≠ 0) :
    J z = 0 ↔ A.eval z = 0 := by
  simp [J, P, Q_ne h]

theorem one_iff {z : ℂ} (h : D.eval z ≠ 0) :
    J z = 1 ↔ B.eval z = 0 := by
  rw [J, div_eq_one_iff_eq (Q_ne h), denominator]
  simp [eq_sub_iff_add_eq]

theorem critical_values {z : ℂ} (h : D.eval z ≠ 0) :
    deriv J z = 0 ↔ J z = 0 ∨ J z = 1 := by
  rw [critical_iff h, zero_iff h, one_iff h]

theorem J_sub_one {z : ℂ} (h : D.eval z ≠ 0) :
    J z - 1 = (B.eval z)^2 / Q.eval z := by
  rw [J, div_sub_one (Q_ne h), denominator]
  simp

theorem degree_A : A.natDegree = 8 := by
  unfold A
  compute_degree!

theorem degree_B : B.natDegree = 12 := by
  unfold B
  compute_degree!

theorem degree_D : D.natDegree = 5 := by
  unfold D
  compute_degree!

theorem degree_P : P.natDegree = 24 := by
  unfold P
  rw [natDegree_mul (by norm_num) (pow_ne_zero _ (show A ≠ 0 by
    intro h
    have := degree_A
    simp [h] at this)), natDegree_pow, degree_A]
  norm_num

theorem degree_Q : Q.natDegree = 5 := by
  unfold Q
  rw [natDegree_mul (by norm_num) (show D ≠ 0 by
    intro h
    have := degree_D
    simp [h] at this), degree_D]
  norm_num

theorem degree_gap : P.natDegree - Q.natDegree = 19 := by
  rw [degree_P, degree_Q]

theorem simple_multiplicity {p : ℂ[X]} {z : ℂ} (h : p.eval z = 0)
    (h' : (derivative p).eval z ≠ 0) : p.rootMultiplicity z = 1 := by
  have hp : p ≠ 0 := by
    intro he
    simp [he] at h'
  exact le_antisymm (not_lt.mp (fun ht => h' ((one_lt_rootMultiplicity_iff_isRoot hp).mp ht).2))
    ((rootMultiplicity_pos hp).mpr h)

theorem simple_roots (p : ℂ[X])
    (h : ∀ {z : ℂ}, p.eval z = 0 → (derivative p).eval z ≠ 0) :
    p.roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_cases he : p.eval z = 0
  · exact (simple_multiplicity he (h he)).le
  · rw [rootMultiplicity_eq_zero he]
    exact Nat.zero_le _

theorem root_counts :
    (A.roots.Nodup ∧ A.roots.card = 8) ∧
    (B.roots.Nodup ∧ B.roots.card = 12) ∧
    (D.roots.Nodup ∧ D.roots.card = 5) := by
  simp only [IsAlgClosed.card_roots_eq_natDegree, degree_A, degree_B, degree_D]
  exact ⟨⟨simple_roots A (fun h => (simple_A h).1), trivial⟩,
    ⟨simple_roots B (fun h => (simple_B h).1), trivial⟩,
    ⟨simple_roots D (fun h => (simple_D h).1), trivial⟩⟩

theorem multiplicities :
    P.roots = 3 • A.roots ∧ (P-Q).roots = 2 • B.roots ∧ Q.roots = D.roots := by
  have he : P - Q = B^2 := by rw [denominator]; ring
  rw [he, roots_pow]
  refine ⟨?_, rfl, ?_⟩
  · unfold P
    rw [roots_mul, roots_pow]
    · simp
      simpa only [C_ofNat] using (roots_C (4 : ℂ))
    · intro h
      have := degree_P
      simp [P, h] at this
  · unfold Q
    rw [roots_mul]
    · simp
      simpa only [C_ofNat] using (roots_C (27 : ℂ))
    · intro h
      have := degree_Q
      simp [Q, h] at this

end S3xS3.Decagon.Belyi

