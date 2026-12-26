module
public import S3xS3.Decagon.Integral

/-! An oriented combinatorial marking of the Farey triangles. No analytic
uniformization or identification of a Belyi map is assumed here. -/
@[expose] public section
namespace S3xS3.Decagon.Dessin
open Matrix

abbrev Dart := Fin 24

/-- Eight cyclically ordered triples of starting vertices (homogeneous coordinates).
The first five are the fan from infinity, the last three are the ears. -/
def v : Dart → Vec 2 :=
  ![![1,0], ![-2,1], ![-1,1], ![1,0], ![-1,1], ![0,1],
    ![1,0], ![0,1], ![1,1], ![1,0], ![1,1], ![2,1], ![1,0], ![2,1], ![3,1],
    ![-1,1], ![-1,2], ![0,1], ![0,1], ![1,2], ![1,1], ![1,1], ![3,2], ![2,1]]

def rot : Dart → Dart :=
  ![1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 16,17,15, 19,20,18, 22,23,21]

def mate : Dart → Dart :=
  ![1,0,3,2,17,6,5,20,9,8,23,12,11,14,13,16,15,4,19,18,7,22,21,10]

def turn (i : Dart) := rot (mate i)

def fixed : Fin 5 → Dart := ![1,16,19,22,14]

def wide : Fin 19 → Dart := ![0,2,4,15,17,5,7,18,20,8,10,21,23,11,13,12,9,6,3]

theorem rotations : ∀ i, rot (rot (rot i)) = i ∧ rot i ≠ i := by decide +kernel
theorem pairs : ∀ i, mate (mate i) = i ∧ mate i ≠ i := by decide +kernel
theorem farey : ∀ i, (v i 0 * v (rot i) 1 - v i 1 * v (rot i) 0).natAbs = 1 := by
  decide +kernel

theorem five : ∀ i, turn (fixed i) = fixed i := by decide +kernel
theorem nineteen : ∀ i : Fin 19, turn (wide i) = wide (i+1) := by decide +kernel
theorem disjoint : ∀ i j, wide i ≠ fixed j := by decide +kernel
theorem all_darts : ∀ i, (∃ j, wide j = i) ∨ (∃ j, fixed j = i) := by decide +kernel
theorem distinct : (∀ i j, wide i = wide j → i = j) ∧
    (∀ i j, fixed i = fixed j → i = j) := by decide +kernel

/-- A transitivity certificate in the form of constancy of invariant colourings. -/
theorem connected {α : Type*} (f : Dart → α)
    (hr : ∀ i, f (rot i) = f i) (hm : ∀ i, f (mate i) = f i) (i : Dart) :
    f i = f (wide 0) := by
  have hw (k : Fin 19) : f (wide k) = f (wide 0) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [show j.succ = j.castSucc + 1 from (by decide +kernel : ∀ k : Fin 18, k.succ = k.castSucc + 1) j, ← nineteen, turn, hr, hm]
      exact ih
  rcases all_darts i with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact hw k
  · have h : ∀ j, ∃ k, mate (fixed j) = wide k := by decide +kernel
    obtain ⟨k',hk'⟩ := h k
    rw [← hm (fixed k), hk', hw]

/-- The upper left block of the same monodromy used on the graph. -/
def A (j : Fin 6) : Mat 2 2 :=
  !![B j 0 0, B j 0 1; B j 1 0, B j 1 1]

def inverse (M : Mat 2 2) : Mat 2 2 := !![M 1 1, -M 0 1; -M 1 0,M 0 0]

/-- Crossing an edge sends its start to the end of its mate. -/
def across : Dart → Mat 2 2 :=
  ![inverse (A 0), A 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, inverse (A 4), A 4,
    inverse (A 1), A 1, 1, inverse (A 2), A 2, 1, inverse (A 3), A 3, 1]

set_option maxHeartbeats 1500000 in
theorem crossing : ∀ i : Dart,
    across (mate i) * across i = 1 ∧
    (across i *ᵥ v i = v (turn i) ∨ across i *ᵥ v i = -v (turn i)) ∧
    (across i *ᵥ v (rot i) = v (mate i) ∨ across i *ᵥ v (rot i) = -v (mate i)) := by
  decide +kernel

theorem single_return : ∀ j : Fin 5, across (fixed j) = A j.castSucc ∧
    across (fixed j) *ᵥ v (fixed j) = v (fixed j) := by decide +kernel

def route : ℕ → Mat 2 2
  | 0 => 1
  | k+1 => across (wide (Fin.ofNat 19 k)) * route k

set_option maxHeartbeats 1500000 in
theorem wide_return : route 19 = A 5 ∧ A 5 = !![1,19;0,1] := by decide +kernel

end S3xS3.Decagon.Dessin
