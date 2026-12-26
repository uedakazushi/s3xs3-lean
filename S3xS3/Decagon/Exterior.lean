module
public import S3xS3.Decagon.Integral
import Mathlib.Tactic.FinCases

/-! The integral fibre calculation in ordered coordinates 01,02,12,03,13,23. -/
@[expose] public section
namespace S3xS3.Decagon
open Matrix

def wedge (x y : Vec 4) : Vec 6 :=
  let minor := fun (i j : Fin 4) => x i * y j - x j * y i
  ![minor 0 1, minor 0 2, minor 1 2, minor 0 3, minor 1 3, minor 2 3]

def variation (i : Fin 6) (x y : Vec 4) : Vec 6 :=
  wedge (B i *ᵥ x) (B i *ᵥ y) - wedge x y

def e₁ : Vec 4 := ![0,0,1,0]
def e₂ : Vec 4 := ![0,0,0,1]
def v₆ : Vec 4 := ![1,0,0,0]

/-- Six variation relations, with dᵢ(x)=1 for the three chosen lifts. -/
def variations : Mat 6 6 := Matrix.of
  ![variation 0 ![-1,0,0,0] e₁, variation 1 ![0,-1,0,0] e₁, variation 2 ![0,1,0,0] e₁,
    variation 0 ![-1,0,0,0] e₂, variation 1 ![0,-1,0,0] e₂, variation 2 ![0,1,0,0] e₂]

def combos : Mat 6 6 :=
  !![-4,5,-3,0,0,0; -2,2,-1,0,0,0; -3,4,-2,0,0,0;
      12,-15,9,-2,2,-1; 24,-30,18,-3,4,-2; 0,0,0,0,0,0]

def last : Vec 6 := ![0,0,0,0,0,1]

/-- No multiplication by 19, or saturation over the rationals, is needed. -/
theorem combinations : combos * variations = 1 - vecMulVec last last := by
  decide +kernel

theorem variations_mem (H : AddSubgroup (Vec 6))
    (h : ∀ i x y, variation i x y ∈ H) (z : Vec 6) :
    z - z 5 • last ∈ H := by
  have aux : z ᵥ* (combos * variations) ∈ H := by
    rw [← vecMul_vecMul, vecMul_eq_sum]
    refine H.sum_mem fun i _ => H.zsmul_mem ?_ _
    fin_cases i <;> apply h
  rw [combinations, vecMul_sub, vecMul_one, vecMul_vecMulVec] at aux
  simpa [last, dotProduct, Fin.sum_univ_succ] using aux

/-- In coinvariants only the last coordinate survives. -/
theorem variation_last (i : Fin 6) (x y : Vec 4) : variation i x y 5 = 0 := by
  have vert (z : Vec 4) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
      (B i *ᵥ z) j = z j := by
    rw [B, add_mulVec, one_mulVec, vecMulVec_mulVec]
    rcases hj with rfl | rfl <;> simp
  change (B i *ᵥ x) 2 * (B i *ᵥ y) 3 - (B i *ᵥ x) 3 * (B i *ᵥ y) 2 -
    (x 2 * y 3 - x 3 * y 2) = 0
  rw [vert x 2 (.inl rfl), vert y 3 (.inr rfl), vert x 3 (.inr rfl),
    vert y 2 (.inl rfl), sub_self]

/-- The difference of the two meridian products kills the remaining coordinate,
independently of the horizontal twist j. -/
theorem kill_fibre (H : AddSubgroup (Vec 6))
    (h : ∀ i x y, variation i x y ∈ H)
    (j : ℤ) (hj : wedge (e₁ + j • v₆) e₂ ∈ H) : H = ⊤ := by
  have hlast : last ∈ H := by
    let w := wedge (e₁ + j • v₆) e₂
    have hw : w 5 = 1 := by simp [w, wedge, e₁, v₆, e₂]
    have h' := variations_mem H h w
    rw [hw, one_smul] at h'
    change w ∈ H at hj
    simpa only [sub_sub_cancel] using H.sub_mem hj h'
  apply top_unique
  intro z _
  simpa using H.add_mem (variations_mem H h z) (H.zsmul_mem hlast (z 5))

end S3xS3.Decagon

namespace S3xS3.Decagon

/-- Exact description of all relations from the six monodromies alone. -/
theorem mem_variations_iff (z : Vec 6) :
    z ∈ AddSubgroup.closure {w | ∃ i x y, w = variation i x y} ↔ z 5 = 0 := by
  constructor
  · let H : AddSubgroup (Vec 6) := (Pi.evalAddMonoidHom (fun _ : Fin 6 => ℤ) 5).ker
    intro hz
    have h : z ∈ H := by
      refine (AddSubgroup.closure_le _).mpr ?_ hz
      rintro _ ⟨i,x,y,rfl⟩
      exact variation_last i x y
    exact h
  · intro hz
    have h := variations_mem (AddSubgroup.closure {w | ∃ i x y, w = variation i x y})
      (fun i x y => AddSubgroup.subset_closure ⟨i,x,y,rfl⟩) z
    simpa [hz] using h

end S3xS3.Decagon
