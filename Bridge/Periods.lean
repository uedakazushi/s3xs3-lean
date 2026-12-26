module
public import CuspGauge
public import BaseCover

/-! The integral affine extension on the entire deck group. Uniqueness
comes from the nonreal period, so no group presentation is needed. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix

abbrev LiftColumns := Vec 2 × Vec 2

def rebase (g : ModularMatrix) (v : LiftColumns) : LiftColumns :=
  (g.val *ᵥ v.1,g.val *ᵥ v.2)

def linear (g : ModularMatrix) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => (g.val i 0 : ℂ) * x 0 + (g.val i 1 : ℂ) * x 1

@[simp] theorem linear_one (x) : linear 1 x = x := by
  ext i
  fin_cases i <;> simp [linear]

theorem linear_mul (g h : ModularMatrix) (x) :
    linear (g*h) x = linear g (linear h x) := by
  funext i
  simp only [linear,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  push_cast
  ring

theorem linear_add (g : ModularMatrix) (x y) :
    linear g (x+y) = linear g x + linear g y := by
  funext i
  simp only [linear,Pi.add_apply]
  ring

namespace Six
variable (S : Six)

def prim (z : ℂ) : Fin 2 → ℂ := ![S.ξ z,S.η z]
def disp (C : LiftColumns) : Fin 2 → ℂ := fun i => S.α*C.1 i + S.β*C.2 i

theorem disp_add (C D : LiftColumns) : S.disp (C+D) = S.disp C + S.disp D := by
  funext i
  simp [disp]
  ring

theorem disp_neg (C : LiftColumns) : S.disp (-C) = -S.disp C := by
  funext i
  simp [disp,add_comm]

theorem disp_rebase (g : ModularMatrix) (C : LiftColumns) :
    S.disp (rebase g C) = linear g (S.disp C) := by
  funext i
  simp only [disp,linear,rebase,mulVec,dotProduct,Fin.sum_univ_two]
  push_cast
  ring

theorem disp_injective : Function.Injective S.disp := by
  intro C D he
  have hh (i : Fin 2) : C.1 i = D.1 i ∧ C.2 i = D.2 i := by
    have h := congrFun he i
    unfold disp at h
    have h' : S.τ * ((C.1 i:ℂ) - D.1 i) = C.2 i - (D.2 i:ℂ) := by
      unfold τ
      have hn := S.β_ne
      field_simp
      linear_combination -h
    have h'' := congrArg Complex.im h'
    simp [S.τ_im,sub_eq_zero] at h''
    refine ⟨h'',?_⟩
    rw [h'',sub_self,mul_zero,eq_comm,sub_eq_zero] at h'
    exact_mod_cast h'
  exact Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2)

def Law (g : ModularMatrix) (C : LiftColumns) : Prop :=
  ∀ z ∈ U, S.prim (mob g z) = linear g (S.prim z) + S.disp C

theorem law_generator (j : Fin 6) : S.Law (generator j) (column j 2,column j 3) := by
  intro z hz
  obtain ⟨hx,hy⟩ := S.shifted j hz
  funext i
  fin_cases i <;> simp [prim,linear,disp,hx,hy,add_assoc]

theorem law_one : S.Law 1 0 := by
  intro z hz
  rw [mob,one_smul,coe_of_mem hz,linear_one]
  funext i
  simp [disp]

variable {S} {g h : ModularMatrix} {C D : LiftColumns}

theorem Law.unique (hc : S.Law g C) (hd : S.Law g D) : C = D := by
  apply S.disp_injective
  exact add_left_cancel ((hc _ (coe_mem UpperHalfPlane.I)).symm.trans
    (hd _ (coe_mem UpperHalfPlane.I)))

theorem Law.mul (hc : S.Law g C) (hd : S.Law h D) :
    S.Law (g*h) (C + rebase g D) := by
  intro z hz
  rw [mob_mul,hc _ (mob_maps _ _),hd _ hz,linear_add,linear_mul,disp_add,disp_rebase]
  abel

theorem Law.inv (hc : S.Law g C) : S.Law g⁻¹ (-rebase g⁻¹ C) := by
  intro z hz
  have he := hc _ (mob_maps g⁻¹ z)
  rw [← mob_mul,mul_inv_cancel,show mob 1 z = z by rw [mob,one_smul,coe_of_mem hz]] at he
  rw [he,linear_add,← linear_mul,inv_mul_cancel,linear_one,disp_neg,disp_rebase]
  abel

variable (S)

theorem exists_law {h : ModularMatrix} (hh : h ∈ Γ) : ∃ C, S.Law h C := by
  induction hh using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; exact ⟨_,S.law_generator j⟩
  | one => exact ⟨_,S.law_one⟩
  | mul x y _ _ hx hy => exact ⟨_,hx.choose_spec.mul hy.choose_spec⟩
  | inv x _ hx => exact ⟨_,hx.choose_spec.inv⟩

def cols (g : Γ) := (S.exists_law g.property).choose
theorem law (g : Γ) : S.Law g.val (S.cols g) := (S.exists_law g.property).choose_spec

theorem cols_mul (g h : Γ) :
    S.cols (g*h) = S.cols g + rebase g.val (S.cols h) :=
  (S.law (g*h)).unique ((S.law g).mul (S.law h))

theorem cols_one : S.cols 1 = 0 := (S.law 1).unique S.law_one

theorem cols_generator (j : Fin 6) :
    S.cols ⟨generator j,generator_mem j⟩ = (column j 2,column j 3) :=
  (S.law _).unique (S.law_generator _)


def twist (g : Γ) (z : ℂ) := ((S.cols g).1 0 : ℂ) - mob g.val z * (S.cols g).1 1

def fibreMap (g : Γ) (z : ℂ) := shear (botRow g.val z) (S.twist g z)

theorem twist_analytic (g : Γ) : AnalyticOnNhd ℂ (S.twist g) U :=
  fun z hz => analyticAt_const.sub ((mob_analytic g.val z hz).mul analyticAt_const)

theorem twist_cocycle (g h : Γ) (z : ℂ) :
    S.twist (g*h) z =
      S.twist g (mob h.val z) + S.twist h z / botRow g.val (mob h.val z) := by
  have hp := projection (complex_det g.val) (botRow_ne g.val (mob_maps h.val z))
    (mob_eq_div g.val (mob_maps h.val z)) ((S.cols h).1 0 : ℂ) ((S.cols h).1 1 : ℂ)
  simp only [twist,Subgroup.coe_mul,cols_mul,Prod.fst_add,rebase,Pi.add_apply,mulVec,
    dotProduct,Fin.sum_univ_two,mob_mul]
  push_cast
  unfold botRow
  linear_combination hp

@[simp] theorem fibreMap_one (z : ℂ) (w : ℂ × ℂ) : S.fibreMap 1 z w = w := by
  simp [fibreMap,shear,twist,cols_one,botRow]

theorem fibreMap_mul (g h : Γ) {z} (hz : z ∈ U) (w : ℂ × ℂ) :
    S.fibreMap (g*h) z w = S.fibreMap g (mob h.val z) (S.fibreMap h z w) := by
  simp only [fibreMap,shear,Subgroup.coe_mul,botRow_mul _ _ hz,twist_cocycle]
  congr 1
  ring

theorem fibreMap_generator (j : Fin 6) (z : ℂ) :
    S.fibreMap ⟨generator j,generator_mem j⟩ z =
      shear (botRow (generator j) z) (slope j z) := by
  rw [fibreMap,twist,cols_generator]
  rfl

theorem law_components (g : Γ) {z : ℂ} (hz : z ∈ U) :
    S.ξ (mob g.val z) = g.val.val 0 0 * S.ξ z + g.val.val 0 1 * S.η z +
      S.α * (S.cols g).1 0 + S.β * (S.cols g).2 0 ∧
    S.η (mob g.val z) = g.val.val 1 0 * S.ξ z + g.val.val 1 1 * S.η z +
      S.α * (S.cols g).1 1 + S.β * (S.cols g).2 1 := by
  have h := S.law g _ hz
  constructor
  · simpa [linear,prim,disp,add_assoc] using congrFun h 0
  · simpa [linear,prim,disp,add_assoc] using congrFun h 1

theorem fibreMap_lattice (g : Γ) {z} (hz : z ∈ U) :
    S.fibreMap g z '' (lattice z S.τ (S.σ z) : Set (ℂ × ℂ)) =
      (lattice (mob g.val z) S.τ (S.σ (mob g.val z)) : Set (ℂ × ℂ)) :=
  shear_lattice (det_eq g.val) (botRow_ne _ hz) (mob_eq_div _ hz)
    S.β_ne (S.law_components g hz).1 (S.law_components g hz).2

def deckOverlap (g : Γ) : Family.Overlap S.family S.family :=
  Family.Overlap.ofShear _ _ (baseMap g.val)
    (A := S.α) (X := fun u => S.ξ u) (Y := fun u => S.η u)
    (X' := fun u => S.ξ (mob g.val u)) (Y' := fun u => S.η (mob g.val u))
    (det_eq g.val) S.β_ne (fun z => botRow_ne _ z.2)
    (fun z => mob_eq_div _ z.2) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun z => (S.law_components g z.2).1) (fun z => (S.law_components g z.2).2)
    (fun _ => 0) continuous_const

theorem lift_eq (g : Γ) (z : U) (w : ℂ × ℂ) :
    (S.deckOverlap g).lift (z,w) = (baseMap g.val z,S.fibreMap g z w) := by
  rw [Family.Overlap.lift_apply]
  change (_, S.fibreMap g z w + 0) = _
  rw [add_zero]
  rfl

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.exists_law
#print axioms S3xS3.Analysis.Six.cols_mul
#print axioms S3xS3.Analysis.Six.fibreMap_mul
#print axioms S3xS3.Analysis.Six.fibreMap_lattice
#print axioms S3xS3.Analysis.Six.deckOverlap
