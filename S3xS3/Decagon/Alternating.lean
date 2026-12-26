module
public import S3xS3.Decagon.Exterior
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

/-! The integral fibre calculation with coefficients in an arbitrary abelian group. -/
@[expose] public section
noncomputable section
namespace S3xS3.Decagon
open Matrix

variable {G : Type} [AddCommGroup G]

def unitVec {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1

theorem units_sum {n : ℕ} (x : Vec n) : ∑ i, x i • unitVec i = x := by
  funext j
  simp [Finset.sum_apply, unitVec, Pi.single_apply]

def sumWith {n : ℕ} (a : Fin n → G) : Vec n →+ G where
  toFun x := ∑ i, x i • a i
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]

theorem sumWith_unit {n : ℕ} (a : Fin n → G) (i : Fin n) :
    sumWith a (unitVec i) = a i := by
  simp [sumWith,unitVec,Pi.single_apply]

theorem on_units {n : ℕ} {f g : Vec n → G}
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (h : ∀ i, f (unitVec i) = g (unitVec i)) (x) : f x = g x := by
  let F := AddMonoidHom.mk' f hf
  let H := AddMonoidHom.mk' g hg
  change F x = H x
  rw [← units_sum x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul,map_zsmul]
  exact congrArg (fun z ↦ x i • z) (h i)

theorem wedge_add_left (x y z : Vec 4) : wedge (x+y) z = wedge x z + wedge y z := by
  funext i
  fin_cases i <;> simp [wedge] <;> ring

theorem wedge_add_right (x y z : Vec 4) : wedge x (y+z) = wedge x y + wedge x z := by
  funext i
  fin_cases i <;> simp [wedge] <;> ring

def minors (F : Vec 4 → Vec 4 → G) : Vec 6 →+ G :=
  let c (i j : Fin 4) := F (unitVec i) (unitVec j)
  sumWith ![c 0 1,c 0 2,c 1 2,c 0 3,c 1 3,c 2 3]

set_option maxHeartbeats 1000000 in
theorem minors_wedge (F : Vec 4 → Vec 4 → G)
    (add : ∀ x y z, F (x+y) z = F x z + F y z)
    (neg : ∀ x y, F y x = -F x y) (alt : ∀ x, F x x = 0)
    (x y : Vec 4) : minors F (wedge x y) = F x y := by
  refine on_units (f := fun z ↦ minors F (wedge z y)) (g := fun z ↦ F z y)
    (fun a b ↦ by rw [wedge_add_left, map_add]) (fun a b ↦ add _ _ _) ?_ x
  intro i
  refine on_units (f := fun z ↦ minors F (wedge (unitVec i) z)) (g := F (unitVec i))
    (fun a b ↦ by rw [wedge_add_right, map_add]) (fun a b ↦ ?_) ?_ y
  · rw [neg (a+b),add,neg a,neg b,neg_add]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [minors, sumWith, Fin.sum_univ_succ, wedge, unitVec, alt]
  all_goals exact (neg _ _).symm

theorem alternating_zero (F : Vec 4 → Vec 4 → G)
    (add : ∀ x y z, F (x+y) z = F x z + F y z)
    (neg : ∀ x y, F y x = -F x y) (alt : ∀ x, F x x = 0)
    (inv : ∀ i x y, F (B i *ᵥ x) (B i *ᵥ y) = F x y)
    (j : ℤ) (wide : F (e₁ + j • v₆) e₂ = 0) (x y : Vec 4) : F x y = 0 := by
  have h := minors_wedge F add neg alt
  have hv (i a b) : variation i a b ∈ (minors F).ker := by
    rw [AddMonoidHom.mem_ker,variation,map_sub,h,h,inv,sub_self]
  have hw : wedge (e₁ + j • v₆) e₂ ∈ (minors F).ker := by
    rw [AddMonoidHom.mem_ker,h,wide]
  have ha : wedge x y ∈ (minors F).ker := by rw [kill_fibre _ hv _ hw]; trivial
  rwa [AddMonoidHom.mem_ker,h] at ha

end S3xS3.Decagon
