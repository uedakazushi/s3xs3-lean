module
public import S3xS3.Decagon.Integral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

/-! Dual form of the integral cycle calculation for arbitrary coefficients. -/
@[expose] public section
noncomputable section
namespace S3xS3.Decagon
open Matrix

def horizontal (v : Vec 4) : Vec 2 := ![v 0,v 1]

def localUnit : Fin 6 → Vec 4 :=
  ![![-1,0,0,0],![0,-1,0,0],![0,1,0,0],![1,1,0,0],![-1,0,0,0],![0,1,0,0]]

theorem localUnit_eval : ∀ i, d i ⬝ᵥ localUnit i = 1 := by decide +kernel

def edgeSection (v : Vec 4) : Chains := fun i ↦ (S *ᵥ horizontal v) i • localUnit i

theorem boundary_section (v) : boundary (edgeSection v) = liftBase (horizontal v) := by
  have he : jumps (edgeSection v) = S *ᵥ horizontal v := by
    funext i
    rw [jumps,edgeSection,dotProduct_smul,localUnit_eval,smul_eq_mul,mul_one]
  rw [boundary_eq,he,mulVec_mulVec,DS,one_mulVec]

theorem edgeSection_add (v w) : edgeSection (v+w) = edgeSection v + edgeSection w := by
  have he : horizontal (v+w) = horizontal v + horizontal w := by funext i; fin_cases i <;> rfl
  funext i
  rw [Pi.add_apply,edgeSection,he,mulVec_add,Pi.add_apply,add_smul]
  rfl

theorem boundary_sub (c e : Chains) : boundary (c-e) = boundary c - boundary e := by
  rw [boundary,boundary,boundary,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply,mulVec_sub]
  abel

theorem boundary_single (i) (v : Vec 4) : boundary (Pi.single i v) = B i *ᵥ v - v := by
  rw [boundary,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem boundary_horizontal (c : Chains) : liftBase (horizontal (boundary c)) = boundary c := by
  rw [boundary_eq]
  funext i
  fin_cases i <;> rfl

variable {G : Type} [AddCommGroup G]
def totalError (L : Fin 6 → Vec 4 →+ G) : Chains →+ G where
  toFun c := ∑ i, L i (c i)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem totalError_single (L : Fin 6 → Vec 4 →+ G) (i) (v) :
    totalError L (Pi.single i v) = L i v := by
  change ∑ j, L j ((Pi.single i v : Chains) j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- All six errors are differences of a single character. -/
theorem solve_errors (L : Fin 6 → Vec 4 →+ G)
    (hloc : ∀ i v, B i *ᵥ v = v → L i v = 0)
    (hsweep : ∀ x, ∑ i, L i (sweep x i) = 0) :
    ∃ r : Vec 4 →+ G, ∀ i v, r (B i *ᵥ v) - r v = L i v := by
  have hc (c : Chains) (h : boundary c = 0) : totalError L c = 0 := by
    apply kill_cycles (totalError L).ker _ (fun x ↦ hsweep x) h
    intro i v hv
    rw [AddMonoidHom.mem_ker,totalError_single,hloc i v hv]
  let r := (totalError L).comp (AddMonoidHom.mk' edgeSection edgeSection_add)
  have he (c : Chains) : r (boundary c) = totalError L c := by
    have h := hc (edgeSection (boundary c) - c) (by
      rw [boundary_sub,boundary_section,boundary_horizontal,sub_self])
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans h)
  refine ⟨r,fun i v ↦ ?_⟩
  rw [← map_sub,← boundary_single,he,totalError_single]

end S3xS3.Decagon
