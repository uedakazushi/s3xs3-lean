module
public import NodalCompact

/-! The two exponential directions at the wide cusp and the exact residual period relation. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

namespace Wide

def second (j : ℤ) (z w : ℂ) := (w - j*z) / 19
def first (j : ℤ) (z w : ℂ) := z + second j z w
def X (j : ℤ) (z w : ℂ) := E (first j z w)
def Y (j : ℤ) (z w : ℂ) := E (second j z w)
def phase (k : ℤ) := E ((k:ℂ)/19)

theorem width_wide : width 5 = 19 := by decide +kernel

theorem exp_norm (z : ℂ) : ‖E z‖ = Real.exp (-2*Real.pi*z.im) := by
  rw [E,Complex.norm_exp]
  congr 1
  simp [Sheet.kappa]

@[simp] theorem phase_norm (k) : ‖phase k‖ = 1 := by simp [phase,exp_norm]
theorem phase_ne (k) : phase k ≠ 0 := E_ne _
theorem phase_reduce (k : ℤ) : ∃ k' ∈ Set.Ico (0 : ℤ) 19, phase k' = phase k := by
  refine ⟨k%19,⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩,
    E_eq.mpr ⟨-(k/19 : ℤ),?_⟩⟩
  have h := congrArg (fun i : ℤ => (i:ℂ)) (Int.emod_add_mul_ediv k 19)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] at h
  push_cast
  linear_combination h/19

theorem E_nome19 (t : ℂ) : E (t/19) = nome 19 t := by
  unfold E nome rate
  push_cast
  congr 1
  ring

theorem residual (j : ℤ) (t τ v z w a b : ℂ) :
    -(z,w) + (a,b) ∈ lattice t τ v ↔
      ∃ k n l : ℤ,
        X j a b = phase k * X j τ v ^ n * nome 19 t ^ l * X j z w ∧
        Y j a b = phase k * Y j τ v ^ n * nome 19 t ^ l * Y j z w := by
  simp only [mem_lattice,X,Y,phase,← E_nome19,← E_zsmul,← E_add,E_eq]
  constructor
  · rintro ⟨i,r,m,n,h⟩
    obtain ⟨h₁,h₂⟩ : (m : ℂ) + n*τ = -z+a ∧ (i : ℂ) - t*r + n*v = -w+b :=
      Prod.mk.inj h
    refine ⟨i-j*m,n,-r,⟨m,?_⟩,⟨0,?_⟩⟩
    · unfold first second
      push_cast
      linear_combination ((j:ℂ)/19-1)*h₁ - h₂/19
    · unfold second
      push_cast
      linear_combination (j:ℂ)/19*h₁ - h₂/19
  · rintro ⟨k,n,l,⟨r,hr⟩,s,hs⟩
    unfold first second at *
    refine ⟨k+19*s+j*(r-s),-l,r-s,n,Prod.ext ?_ ?_⟩
    · change (↑(r-s) : ℂ) + n*τ = -z+a
      push_cast
      linear_combination hs - hr
    · change (↑(k+19*s+j*(r-s)) : ℂ) - t*↑(-l) + n*v = -w+b
      push_cast
      linear_combination - (j:ℂ) * hr + ((j:ℂ)-19)*hs

def decode (j : ℤ) (x y : ℂ) : ℂ × ℂ :=
  (L x - L y,(j:ℂ)*(L x - L y) + 19*L y)

theorem decode_first (j : ℤ) {x y} (hx : x ≠ 0) :
    X j (decode j x y).1 (decode j x y).2 = x := by
  rw [X,show first j (decode j x y).1 (decode j x y).2 = L x by
    simp only [first,second,decode]; ring,E_L hx]

theorem decode_second (j : ℤ) {x y} (hy : y ≠ 0) :
    Y j (decode j x y).1 (decode j x y).2 = y := by
  rw [Y,show second j (decode j x y).1 (decode j x y).2 = L y by
    simp only [second,decode]; ring,E_L hy]

/-- A sign selects the contracting direction without changing the chosen
period or the generator of the first meridian. -/
structure Angle (S : Six) where
  j : ℤ
  ε : ℤ
  sign : ε * ε = 1
  small : ‖X j S.τ (S.localPeriod 5 0) ^ ε‖ < 1
  large : 1 < ‖Y j S.τ (S.localPeriod 5 0) ^ ε‖

theorem find_j {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ j : ℤ, b < j*a ∧ j*a < b + 19*a := by
  refine ⟨⌊b/a⌋+1,?_⟩
  have hi := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (b/a))
  have hl := (le_div_iff₀ ha).mp (Int.floor_le (b/a))
  push_cast
  constructor <;> linarith

theorem angle_exists (S : Six) : Nonempty (Angle S) := by
  let v := S.localPeriod 5 0
  obtain ⟨ε,hε,hp⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ 0 < ε * S.τ.im := by
    rcases lt_or_gt_of_ne S.τ_im with h|h
    · exact ⟨-1,by norm_num,by simp [h]⟩
    · exact ⟨1,by norm_num,by simp [h]⟩
  obtain ⟨j,hj,hj'⟩ := find_j hp (ε*v.im)
  have h₁ : 0 < ((ε:ℂ) * first j S.τ v).im := by
    simp [first,second]
    linarith
  have h₂ : ((ε:ℂ) * second j S.τ v).im < 0 := by
    simp [second]
    linarith
  refine ⟨j,ε,hε,?_,?_⟩
  · rw [X,← E_zsmul,exp_norm,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by have := Real.pi_pos; linarith) h₁
  · rw [Y,← E_zsmul,exp_norm,Real.one_lt_exp_iff]
    exact mul_pos_of_neg_of_neg (by have := Real.pi_pos; linarith) h₂


namespace Angle
variable {S : Six} (θ : Angle S)

def α (q : ℂ) := (X θ.j S.τ (S.localPeriod 5 q)) ^ θ.ε
def β (q : ℂ) := (Y θ.j S.τ (S.localPeriod 5 q)) ^ θ.ε
def A (k m : ℤ) (q : ℂ) := phase k * θ.α q ^ m
def B (k m : ℤ) (q : ℂ) := phase k * θ.β q ^ m

theorem α_ne (q) : θ.α q ≠ 0 := zpow_ne_zero _ (E_ne _)
theorem β_ne (q) : θ.β q ≠ 0 := zpow_ne_zero _ (E_ne _)
theorem A_ne (k m q) : θ.A k m q ≠ 0 := mul_ne_zero (phase_ne _) (zpow_ne_zero _ (θ.α_ne q))
theorem B_ne (k m q) : θ.B k m q ≠ 0 := mul_ne_zero (phase_ne _) (zpow_ne_zero _ (θ.β_ne q))

theorem α_hol : AnalyticAt ℂ θ.α 0 := by
  have h : AnalyticAt ℂ (fun q => X θ.j S.τ (S.localPeriod 5 q)) 0 :=
    (E_hol _).comp (analyticAt_const.add (((S.localPeriod_hol 5).sub
      analyticAt_const).div analyticAt_const (by norm_num : (19:ℂ) ≠ 0)))
  exact h.zpow (E_ne _)

theorem β_hol : AnalyticAt ℂ θ.β 0 := by
  have h : AnalyticAt ℂ (fun q => Y θ.j S.τ (S.localPeriod 5 q)) 0 :=
    (E_hol _).comp (((S.localPeriod_hol 5).sub analyticAt_const).div
      analyticAt_const (by norm_num : (19:ℂ) ≠ 0))
  exact h.zpow (E_ne _)

theorem A_hol (k m) : AnalyticAt ℂ (θ.A k m) 0 :=
  analyticAt_const.mul (θ.α_hol.zpow (θ.α_ne _))

theorem B_hol (k m) : AnalyticAt ℂ (θ.B k m) 0 :=
  analyticAt_const.mul (θ.β_hol.zpow (θ.β_ne _))

theorem residual_iff (t z w a b : ℂ) :
    let q := nome 19 t; -(z,w) + (a,b) ∈ lattice t S.τ (S.localPeriod 5 q) ↔
      ∃ k ∈ Set.Ico (0 : ℤ) 19, ∃ m l : ℤ,
        X θ.j a b = θ.A k m q * q ^ l * X θ.j z w ∧
        Y θ.j a b = θ.B k m q * q ^ l * Y θ.j z w := by
  dsimp only
  rw [residual θ.j]
  constructor
  · rintro ⟨k,n,l,h⟩
    obtain ⟨k',hk',he⟩ := phase_reduce k
    refine ⟨k',hk',θ.ε*n,l,?_⟩
    simpa only [A,B,α,β,he,← zpow_mul,← mul_assoc,θ.sign,one_mul] using h
  · rintro ⟨k,_,m,l,h⟩
    refine ⟨k,θ.ε*m,l,?_⟩
    simpa only [A,B,α,β,← zpow_mul] using h

end Angle

end Wide

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Wide.residual
#print axioms S3xS3.Analysis.Wide.angle_exists
#print axioms S3xS3.Analysis.Wide.Angle.residual_iff
