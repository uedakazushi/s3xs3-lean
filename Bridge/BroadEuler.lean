module
public import BroadStrata

/-! Remove the diagonal nineteenth roots of unity in the logarithmic coordinates. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet


open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap
namespace Six
local notation "W" => ℂ × ℂ
local notation "I" => unitInterval
variable (S : Six) {G : Type} [AddCommGroup G]

open Stratum Wide

/-- A logarithm of the non-torsion period in either multiplicative coordinate. -/
def panelLog (i : Bool) := Analysis.L (if i then S.angle.β 0 else S.angle.α 0)

theorem panelLog_exp (i : Bool) :
    E (S.panelLog i) = if i then S.angle.β 0 else S.angle.α 0 := by
  apply E_L
  split
  · exact S.angle.β_ne _
  · exact S.angle.α_ne _

theorem panelLog_im (i : Bool) : (S.panelLog i).im ≠ 0 := by
  intro h
  have he := Wide.exp_norm (S.panelLog i)
  rw [S.panelLog_exp,h,mul_zero,Real.exp_zero] at he
  cases i
  · exact S.angle.small.ne he
  · exact S.angle.large.ne' he

theorem factor_exp (i : Bool) (k m : ℤ) :
    S.angle.factor i k m 0 = E (k/19 + m*S.panelLog i) := by
  rw [E_add,E_zsmul,S.panelLog_exp]
  cases i <;> rfl

theorem broadNode_periodic (i : Bool) : Periodic (S.broadNode i) := by
  refine periodic_line (d := 1/19) (by norm_num) (S.panelLog_im (!i)) ?_
  intro x y
  rw [broadNode,broadNode,S.broadPoint_eq i _ _ (E_ne _) (E_ne _)]
  simp only [mul_zero,true_and,S.factor_exp,← E_add,E_eq,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  constructor
  · rintro ⟨k,m,l,he⟩
    refine ⟨k+19*l,m,?_⟩
    rw [he]
    push_cast
    ring
  · rintro ⟨k,m,he⟩
    refine ⟨k,m,0,?_⟩
    rw [Int.cast_zero]
    linear_combination he

theorem broadAxis_periodic (i : Bool) : Periodic (S.broadAxis i) := by
  refine periodic_plane (d := 1/19) (by norm_num) (S.panelLog_im i)
    (S.panelLog (!i)-S.panelLog i) ?_
  intro x y
  rw [broadAxis,broadAxis,S.broadPoint_eq i _ _ (E_ne _) (E_ne _)]
  simp only [S.factor_exp,← E_add,E_eq,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  constructor
  · rintro ⟨k,m,⟨l,he⟩,t,he'⟩
    refine ⟨k+19*l,m,t-l,?_,?_⟩ <;> push_cast
    · linear_combination he
    · linear_combination he' - he
  · rintro ⟨k,m,l,he,he'⟩
    refine ⟨k,m,⟨0,?_⟩,l,?_⟩
    · rw [Int.cast_zero]
      linear_combination he
    · linear_combination he + he'

theorem broad_preserves [TopologicalSpace.MetrizableSpace S.Model] [OpenBound S.Model] :
    Preserves S.openPart (S.endSet (some 5)) := by
  rw [S.broad_set]
  have ha (i) := (S.broadAxis_periodic i).preserves (S.broadAxis_along i)
  have hb (i) := (S.broadNode_periodic i).preserves (S.broadNode_along i)
  exact ((ha false).both (ha true) S.faces_disjoint).join
    ((hb false).both (hb true) S.curves_disjoint) S.broad_disjoint

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.panelLog_im
#print axioms S3xS3.Analysis.Six.broadAxis_periodic
#print axioms S3xS3.Analysis.Six.broadNode_periodic
#print axioms S3xS3.Analysis.Six.broad_preserves
