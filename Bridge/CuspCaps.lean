module
public import CuspCylinder

/-! Disc parametrizations of the meridians on all components over the six cusps. -/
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

open Wide

theorem thin_caps (i : Fin 5) : (S.rad i.castSucc).Caps (S.cuspMap i.castSucc) 0 := by
  let j := i.castSucc
  let F (x : (S.rad j).Solid) := triple (E x.2.2) (x.1.val / E x.2.2) x.2.1
  have hf : Continuous F := by
    have hc := E_cont.comp (continuous_snd.snd : Continuous
      (fun x : (S.rad j).Solid ↦ x.2.2))
    exact triple_cont hc ((continuous_subtype_val.comp continuous_fst).div hc
      (fun _ ↦ E_ne _)) continuous_snd.fst
  have hd (x) : F x ∈ (S.disc j).nodal.domain := by
    change E x.2.2 * (x.1.val / E x.2.2) ∈ Metric.ball 0 (S.disc j).r
    rw [mul_div_cancel₀ _ (E_ne _)]
    exact S.rad_mem j x.1
  refine ⟨⟨_,(S.thin i).homeo.continuousOn.comp_continuous hf hd⟩,?_⟩
  intro x
  change (S.thin i).view (F ((S.rad j).q x.1,x.2 - 0)) = S.cuspMap j x
  rw [sub_zero,S.cuspMap_eq]
  exact S.thin_live i (S.rad_mem j ((S.rad j).q x.1)) (E_ne _) _ _

def secondShift : C((S.rad 5).logs,W) :=
  ⟨fun z ↦ diagonal S.angle.j z.val,continuous_subtype_val.prodMk
    (continuous_const.mul continuous_subtype_val)⟩

theorem shift_jump (z) :
    S.secondShift ((S.rad 5).wind z) =
      S.secondShift z + S.fixedPeriod 5 (e₁ + S.angle.j • v₆) ((S.rad 5).q z) := by
  change diagonal S.angle.j (z.val+1) = diagonal S.angle.j z.val +
    periodHom 0 _ _ (localBasis 5 *ᵥ _)
  rw [wide_identity.1,one_mulVec]
  exact (diagonal_jump _ _ _ _ _).symm

private theorem diag_X (j : ℤ) (z : ℂ) (w : W) :
    E z * Wide.X j (w-diagonal j z).1 (w-diagonal j z).2 = Wide.X j w.1 w.2 := by
  unfold Wide.X
  rw [← E_add]
  congr 1
  simp only [first,second,diagonal,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem diag_Y (j : ℤ) (z : ℂ) (w : W) :
    Wide.Y j (w-diagonal j z).1 (w-diagonal j z).2 = Wide.Y j w.1 w.2 := by
  unfold Wide.Y
  congr 1
  simp only [second,diagonal,Prod.fst_sub,Prod.snd_sub]
  ring

theorem broad_caps (i : Bool) : (S.rad 5).Caps (S.cuspMap 5) (if i then S.secondShift else 0) := by
  let j := S.angle.j
  let R := S.rad 5
  let x (u : R.Solid) := Wide.X j u.2.1 u.2.2
  let y (u : R.Solid) := Wide.Y j u.2.1 u.2.2
  have hx : Continuous x := by unfold x Wide.X first second; exact E_cont.comp (by fun_prop)
  have hy : Continuous y := by unfold y Wide.Y second; exact E_cont.comp (by fun_prop)
  let a := if i then y else x
  let b := if i then x else y
  have ha : Continuous a := by cases i; exact hx; exact hy
  have hb : Continuous b := by cases i; exact hy; exact hx
  have hn (u) : a u ≠ 0 := by cases i <;> exact E_ne _
  have hm (u) : b u ≠ 0 := by cases i <;> exact E_ne _
  let F (u : R.Solid) := triple (a u) (u.1.val / a u) (b u)
  have hf : Continuous F := triple_cont ha
    ((continuous_subtype_val.comp continuous_fst).div ha hn) hb
  have he (u) : node (F u) = u.1.val := mul_div_cancel₀ _ (hn u)
  have hd (u) : F u ∈ (S.angle.patch (S.disc 5) i).domain :=
    ⟨show node (F u) ∈ Metric.ball 0 (S.disc 5).r by rw [he]; exact S.rad_mem _ _, hm u⟩
  refine ⟨⟨_,(S.broad i).homeo.continuousOn.comp_continuous hf hd⟩,?_⟩
  intro u
  let v := R.down (if i then S.secondShift else 0) u
  change (S.broad i).view (F v) = S.cuspMap 5 u
  rw [S.cuspMap_eq]
  refine S.broad_live i (S.rad_mem 5 (R.q u.1)) (E_ne _) (he v) (hm v) u.2.1 u.2.2 ?_ ?_
  · unfold panel
    split
    · next hi =>
        rw [he]
        change E u.1.val * b v = _
        simp only [b,v,hi,ite_true]
        exact diag_X j u.1.val u.2
    · next hi =>
        change a v = _
        simp only [a,v,ite_eq_right hi]
        change Wide.X j (u.2 - 0).1 (u.2 - 0).2 = Wide.X j _ _
        rw [sub_zero]
  · unfold panel
    split
    · next hi =>
        change a v = _
        simp only [a,v,hi,ite_true]
        exact diag_Y j u.1.val u.2
    · next hi =>
        change b v = _
        simp only [b,v,ite_eq_right hi]
        change Wide.Y j (u.2 - 0).1 (u.2 - 0).2 = Wide.Y j _ _
        rw [sub_zero]

theorem cusp_caps (i : Fin 6) : (S.rad i).Caps (S.cuspMap i) 0 := by
  cases i using Fin.lastCases with
  | last => exact S.broad_caps false
  | cast j => exact S.thin_caps j


namespace RadialPrimitive
variable {S} {ω : Two S.Model G} (P : S.RadialPrimitive ω)

def cusp (i : Fin 6) := pull (S.cuspLift i) P.b

theorem cusp_primitive (i) : Primitive ω (S.cuspMap i) (P.cusp i) :=
  P.main.pull _

theorem cusp_turn (i) : pull (S.rad i).turn (P.cusp i) = P.cusp i := by
  change pull ((S.cuspLift i).comp (S.rad i).turn) P.b = _
  rw [show (S.cuspLift i).comp (S.rad i).turn = (S.act (gen i)).comp (S.cuspLift i)
    from ContinuousMap.ext (S.cuspLift_turn i)]
  exact congrArg (pull (S.cuspLift i)) (P.invariant (gen i))

theorem mixed_zero (hω : Solvable ω) (i) (v : Vec 4) (hv : d i ⬝ᵥ v = 0) :
    Flux (P.cusp i) (S.rad i).turn ((S.rad i).vert (S.fixedPeriod i v)) 0 := by
  let _ := S.model_hausdorff
  exact (S.cusp_caps i).first hω (P.cusp_primitive i) (S.cuspMap_vert i v hv)

theorem vertical_zero (hω : Solvable ω) (t : S.active) (v w : Vec 4) :
    P.value t v w = 0 := by
  let _ := S.model_hausdorff
  let e := e₁ + S.angle.j • v₆
  have he : d 5 ⬝ᵥ e = 0 := by simp [e,e₁,v₆,d,dotProduct,Fin.sum_univ_four]
  have hd : d 5 ⬝ᵥ e₂ = 0 := by simp [e₂,d,dotProduct,Fin.sum_univ_four]
  let z := Classical.arbitrary (S.rad 5).logs
  obtain ⟨f,hf,ht⟩ := S.atHeight 5 z
  apply P.zero_of_wide (S.above 5 z) _ t v w
  have hr : Rel (P.fibre (S.above 5 z)) (P.cusp 5) f 0 :=
    Rel.zero.mpr (congrArg (fun g : C(W,S.Vectors) ↦ pull g P.b)
      (show (S.cuspLift 5).comp f = S.markAt (S.above 5 z) from ContinuousMap.ext hf))
  have hc : (S.rad 5).Caps (S.cuspMap 5) S.secondShift := S.broad_caps true
  have h := hc.difference (S.cusp_caps 5) hω (P.cusp_primitive 5) (S.cuspMap_vert 5 e₂ hd)
    (S.cuspMap_vert 5 e he) S.shift_jump
  exact (P.flux _ e e₂).unique (h.pull hr (ht e he) (ht e₂ hd) (S.trans_comm _ _ _))

end RadialPrimitive

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.cusp_caps
#print axioms S3xS3.Analysis.Six.broad_caps
#print axioms S3xS3.Analysis.Six.RadialPrimitive.mixed_zero
#print axioms S3xS3.Analysis.Six.RadialPrimitive.vertical_zero
