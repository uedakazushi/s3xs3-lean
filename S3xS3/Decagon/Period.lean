module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parabolic periods of the marked decagon

The four entries `u,v,w,s` are the middle entries of the normalized
translation vector `(0,u,v,w,s,0)`. The third coordinate records the primitive of
the determinant pairing. No existence assertion about primitives or monodromy is
built into the computations here.
-/

@[expose] public section

namespace S3xS3.Decagon.Period

section Algebra

variable {R : Type*} [CommRing R]

/-- A parabolic step of width `n` along `(p,q)`, with translation `n * k • (p,q)`.
In particular the central correction term is `n * k^2`, without division by `n`. -/
def step (p q n k : R) (t : R × R × R) : R × R × R :=
  let d := n * (p * t.2.1 - q * t.1 + k)
  (t.1 + p * d, t.2.1 + q * d, t.2.2 + k * d)

/-- The six marked generators act on the left, so the last acts first. -/
def circuit (u v w s : R) (t : R × R × R) : R × R × R :=
  step (-2) 1 1 0 (step (-1) 2 1 u (step 1 2 1 v
    (step 3 2 1 w (step 3 1 1 s (step 1 0 19 0 t)))))

def dx (u v w s : R) : R := 5*u - 9*v + 13*w - 16*s
def dy (u v w s : R) : R := -u + v - w + s

/-- Central displacement at the origin before solving the two linear equations. -/
def central (u v w s : R) : R :=
  u^2 + v^2 + w^2 + s^2 - 4*u*v + 8*u*w - 11*u*s - 4*v*w + 7*v*s - 3*w*s

set_option maxHeartbeats 1500000 in
theorem circuit_eq (u v w s x y z : R) :
    circuit u v w s (x,y,z) =
      (x + dx u v w s, y + dy u v w s,
       z + dx u v w s * y - dy u v w s * x + central u v w s) := by
  simp only [circuit, step, dx, dy, central, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- Integral extraction of the second parameter, including in characteristic two. -/
def coord (v w s : R) : R := v - 2*w + 3*s

theorem parabolic_basis (u v w s : R) :
    dx u v w s = 0 ∧ dy u v w s = 0 ↔
    ∃! b : R, v = 2*u + 3*b ∧ w = u + 7*b ∧ s = 4*b := by
  constructor
  · rintro ⟨hx,hy⟩
    unfold dx at hx
    unfold dy at hy
    refine ⟨coord v w s, ⟨?_, ?_, ?_⟩, ?_⟩
    · unfold coord
      linear_combination hx + 7*hy
    · unfold coord
      linear_combination 2*hx + 11*hy
    · unfold coord
      linear_combination hx + 5*hy
    · rintro b ⟨hv,hw,hs⟩
      rw [hv,hw,hs]
      unfold coord
      ring
  · rintro ⟨b,⟨rfl,rfl,rfl⟩,_⟩
    unfold dx dy
    constructor <;> ring

theorem central_polynomial (a b : R) :
    central a (2*a + 3*b) (a + 7*b) (4*b) = -2 * (a^2 - a*b + 5*b^2) := by
  unfold central
  ring

theorem circuit_normal (a b x y z : R) :
    circuit a (2*a + 3*b) (a + 7*b) (4*b) (x,y,z) =
    (x,y,z - 2 * (a^2 - a*b + 5*b^2)) := by
  rw [circuit_eq, central_polynomial]
  simp only [dx, dy, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- Translation of the first primitive and the corresponding correction to the second. -/
def shift (a b : R) (t : R × R × R) : R × R × R :=
  (t.1 + a, t.2.1 + b, t.2.2 + a*t.2.1 - b*t.1)

theorem shift_step (a b p q n k : R) (t : R × R × R) :
    shift a b (step p q n k t) =
      step p q n (k - (p*b - q*a)) (shift a b t) := by
  simp only [shift, step, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- The last coefficient `r` measures the translation in units of width nineteen. -/
def fullCircuit (l u v w s r : R) (t : R × R × R) : R × R × R :=
  step (-2) 1 1 l (step (-1) 2 1 u (step 1 2 1 v
    (step 3 2 1 w (step 3 1 1 s (step 1 0 19 r t)))))

/-- One simultaneous change of integration constants kills the two end parameters.
The same formula works integrally when each translation is a multiple of its width. -/
theorem normalize (l u v w s r : R) (t : R × R × R) :
    shift (-l-2*r) r (fullCircuit l u v w s r t) =
    circuit (u-2*l-3*r) (v-2*l-5*r) (w-2*l-7*r) (s-l-5*r) (shift (-l-2*r) r t) := by
  simp only [fullCircuit, shift_step, circuit]
  ring_nf

/-- The lifted action is already trivial if it has one fixed point. -/
theorem circuit_eq_id_of_fixed {u v w s : R} {t : R × R × R}
    (h : circuit u v w s t = t) : circuit u v w s = id := by
  obtain ⟨x,y,z⟩ := t
  rw [circuit_eq, Prod.mk.injEq, Prod.mk.injEq] at h
  have hx : dx u v w s = 0 := add_eq_left.mp h.1
  have hy : dy u v w s = 0 := add_eq_left.mp h.2.1
  have hc : central u v w s = 0 := by simpa [hx,hy] using h.2.2
  funext ⟨a,b,c⟩
  simp [circuit_eq, hx, hy, hc]

end Algebra

/-- The period ratio required for the extra elliptic quotient. -/
theorem quadratic_ratio {a b : ℂ} (h : a^2 - a*b + 5*b^2 = 0)
    (hn : ¬(a = 0 ∧ b = 0)) :
    b ≠ 0 ∧ (-a/b)^2 + (-a/b) + 5 = 0 ∧ (-a/b).im ≠ 0 := by
  have hb : b ≠ 0 := by
    intro hb
    rw [hb] at h
    exact hn ⟨by simpa using h, hb⟩
  have ht : (-a/b)^2 + (-a/b) + 5 = 0 := by
    field_simp
    linear_combination h
  refine ⟨hb,ht,?_⟩
  generalize (-a/b) = t at ht ⊢
  intro hi
  have hr : (t.re : ℂ) = t := Complex.ext rfl hi.symm
  have hR : t.re^2 + t.re + 5 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rwa [hr]
  nlinarith [sq_nonneg (2*t.re + 1)]

/-- Closing the lifted period action at the origin and excluding the zero tuple
suffice to recover the nonreal period ratio. -/
theorem nonreal_period {u v w s : ℂ} (h : circuit u v w s (0,0,0) = (0,0,0))
    (hn : ¬(u = 0 ∧ v = 0 ∧ w = 0 ∧ s = 0)) :
    ∃ b : ℂ, v = 2*u + 3*b ∧ w = u + 7*b ∧ s = 4*b ∧
      b ≠ 0 ∧ (-u/b)^2 + (-u/b) + 5 = 0 ∧ (-u/b).im ≠ 0 := by
  simp only [circuit_eq, Prod.mk.injEq, zero_add, mul_zero, sub_zero] at h
  obtain ⟨b,⟨hv,hw,hs⟩,_⟩ := (parabolic_basis u v w s).mp ⟨h.1,h.2.1⟩
  refine ⟨b,hv,hw,hs,quadratic_ratio ?_ ?_⟩
  · have hc := h.2.2
    rw [hv,hw,hs,central_polynomial] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by norm_num)
  · rintro ⟨hu,hb⟩
    exact hn (by simp [hv,hw,hs,hu,hb])

/-- A tuple of translations that can all be killed by a common shift. -/
def Coboundary {R : Type*} [CommRing R] (l u v w s r : R) : Prop :=
  ∃ a b : R, l = (-2)*b - a ∧ u = -b - 2*a ∧ v = b - 2*a ∧
    w = 3*b - 2*a ∧ s = 3*b - a ∧ r = b

/-- The contribution of each cusp is its width times one of the coefficients
`l,u,v,w,s,r`. Closure at a single point and nontriviality modulo the choice of
primitive give a unique pair of normalized parameters and a nonreal period. -/
theorem period_of_fixed {l u v w s r : ℂ} {t : ℂ × ℂ × ℂ}
    (h : fullCircuit l u v w s r t = t) (hn : ¬ Coboundary l u v w s r) :
    ∃! p : ℂ × ℂ,
      u-2*l-3*r = p.1 ∧ v-2*l-5*r = 2*p.1 + 3*p.2 ∧
      w-2*l-7*r = p.1 + 7*p.2 ∧ s-l-5*r = 4*p.2 ∧
      p.2 ≠ 0 ∧ (-p.1/p.2)^2 + (-p.1/p.2) + 5 = 0 ∧ (-p.1/p.2).im ≠ 0 := by
  have hf := congrArg (shift (-l-2*r) r) h
  rw [normalize] at hf
  have hn' : ¬ (u-2*l-3*r = 0 ∧ v-2*l-5*r = 0 ∧ w-2*l-7*r = 0 ∧ s-l-5*r = 0) := by
    rintro ⟨hu,hv,hw,hs⟩
    refine hn ⟨-l-2*r, r, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · ring
    · linear_combination hu
    · linear_combination hv
    · linear_combination hw
    · linear_combination hs
  obtain ⟨b,hv,hw,hs,hr⟩ :=
    nonreal_period (congrFun (circuit_eq_id_of_fixed hf) (0,0,0)) hn'
  refine ⟨(u-2*l-3*r,b), ⟨rfl,hv,hw,hs,hr⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hz,ha,_⟩
  change u-2*l-3*r = x at hx
  change s-l-5*r = 4*y at ha
  exact Prod.ext hx.symm (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (ha.symm.trans hs))

end S3xS3.Decagon.Period
