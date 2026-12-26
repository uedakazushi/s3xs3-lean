module
public import DiscCylinder
public import Mathlib.Analysis.Complex.CoveringMap

/-! Continuous logarithms on simply connected domains and descent through one turn. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

theorem log_lift {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p : C(X,ℂ)) (hp : ∀ x, p x ≠ 0) :
    ∃ u : C(X,ℂ), ∀ x, E (u x) = p x := by
  let o := Classical.arbitrary X
  obtain ⟨g,⟨_,hg⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    p (Complex.exp_log (hp o)) (fun x ↦ hp x)
  refine ⟨⟨fun x ↦ g x / Sheet.kappa,g.continuous.div_const _⟩,fun x ↦ ?_⟩
  change Complex.exp (Sheet.kappa * (g x / Sheet.kappa)) = _
  rw [mul_div_cancel₀ _ Sheet.kappa_ne]
  exact congrFun hg x

namespace Radius
variable (R : Radius)

theorem lift {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p : C(X,ℂ)) (hp : ∀ x, p x ∈ R.disk)
    (hn : ∀ x, p x ≠ 0) : ∃ u : C(X,R.logs), ∀ x, E (u x).val = p x := by
  obtain ⟨u,hu⟩ := log_lift p hn
  have hm (x) : u x ∈ R.logs := by
    change E (u x) ∈ R.disk
    rw [hu]; exact hp x
  exact ⟨⟨fun x ↦ ⟨u x,hm x⟩,u.continuous.subtype_mk _⟩,hu⟩

theorem shift_mem (z : R.logs) (n : ℤ) : z.val + (n : ℂ) ∈ R.logs := by
  change E _ ∈ R.disk
  rw [E_add,E_int,mul_one]
  exact z.property

def shiftLog (z : R.logs) (n : ℤ) : R.logs := ⟨_,R.shift_mem z n⟩

theorem shiftLog_add (z : R.logs) (n : ℤ) :
    R.shiftLog z (n+1) = R.wind (R.shiftLog z n) := by
  apply Subtype.ext
  change z.val + ((n + 1 : ℤ) : ℂ) = z.val + n + 1
  rw [Int.cast_add,Int.cast_one,add_assoc]

theorem integral_shifts {Y : Type} (f : R.logs → Y) (h : ∀ z, f (R.wind z) = f z)
    (z : R.logs) (n : ℤ) : f (R.shiftLog z n) = f z := by
  induction n using Int.induction_on with
  | zero => rw [show R.shiftLog z 0 = z by apply Subtype.ext; simp [shiftLog]]
  | succ n ih => rw [R.shiftLog_add,h,ih]
  | pred n ih =>
    rw [← h (R.shiftLog z _),← R.shiftLog_add,sub_add_cancel,ih]

theorem through_q {G : Type} [Zero G] (f : R.logs → G) (h : ∀ z, f (R.wind z) = f z) :
    ∃ a : ℂ → G, ∀ z : R.logs, a (E z.val) = f z := by
  classical
  refine ⟨fun q ↦ if hq : L q ∈ R.logs then f ⟨_,hq⟩ else 0,fun z ↦ ?_⟩
  have hl : L (E z.val) ∈ R.logs := by
    change E (L (E z.val)) ∈ R.disk
    rw [E_L (E_ne _)]
    exact z.property
  dsimp only
  rw [dite_eq_left hl]
  obtain ⟨n,hn⟩ := E_eq.mp (E_L (E_ne z.val))
  exact (congrArg f (show (⟨_,hl⟩ : R.logs) = R.shiftLog z n from Subtype.ext hn)).trans
    (R.integral_shifts f h z n)

end Radius

end S3xS3.Analysis
#print axioms S3xS3.Analysis.log_lift
#print axioms S3xS3.Analysis.Radius.lift
#print axioms S3xS3.Analysis.Radius.through_q
