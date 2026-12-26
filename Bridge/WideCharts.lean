module
public import WideTorus

/-! The two wide charts, with opposite signs for the extended volume coefficients. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff
namespace Wide

def swap23 (x : ComplexModel) := triple (x 0) (x 2) (x 1)
def mulLast (x : ComplexModel) := triple (x 0) (x 1) (x 0 * x 2)

theorem swap23_hol (x) : ContDiffAt ℂ ω swap23 x :=
  triple_hol (ev_hol 0 x) (ev_hol 2 x) (ev_hol 1 x)
theorem mulLast_hol (x) : ContDiffAt ℂ ω mulLast x :=
  triple_hol (ev_hol 0 x) (ev_hol 1 x) ((ev_hol 0 x).mul (ev_hol 2 x))

theorem swap23_jac (x) : jac swap23 x = -1 := by
  have he : swap23 = vertical id id 0 1 1 0 := by funext y; simp [swap23,vertical]
  rw [he,vertical_jac _ _ _ _ _ _ _ analyticAt_id analyticAt_id]
  simp

theorem mulLast_jac (x) : jac mulLast x = x 0 := by
  have he : mulLast = tri id (fun _ => 0) id (fun _ => 0) (fun _ => 0) := by
    funext y
    simp [mulLast,tri]
  rw [he,tri_jac analyticAt_id analyticAt_const analyticAt_id analyticAt_const analyticAt_const]
  simp

def panel (i : Bool) (x : ComplexModel) :=
  if i then triple (node x) (node x * x 2) (x 0)
  else triple (node x) (x 0) (x 2)

theorem panel_base (i x) : panel i x 0 = node x := by cases i <;> rfl

theorem panel_ne (i) {x} (hn : node x ≠ 0) (hz : x 2 ≠ 0) :
    panel i x 1 ≠ 0 ∧ panel i x 2 ≠ 0 := by
  cases i
  · exact ⟨(node_ne hn).1,hz⟩
  · exact ⟨mul_ne_zero hn hz,(node_ne hn).1⟩

theorem panel_hol (i x) : ContDiffAt ℂ ω (panel i) x := by
  cases i
  · exact triple_hol (node_hol x) (ev_hol 0 x) (ev_hol 2 x)
  · exact triple_hol (node_hol x) ((node_hol x).mul (ev_hol 2 x)) (ev_hol 0 x)

theorem panel_jac (i x) : jac (panel i) x = if i then node x * x 0 else -x 0 := by
  have h : panel false = swap23 ∘ nodeMap := rfl
  have he : jac (panel false) x = -x 0 := by
    rw [h,jac_chain ((nodeMap_hol x).differentiableAt (by simp))
      ((swap23_hol _).differentiableAt (by simp)),swap23_jac,nodeMap_jac,neg_one_mul]
  cases i
  · exact he
  · have he' : panel true = swap23 ∘ mulLast ∘ panel false := rfl
    rw [he',jac_chain (((mulLast_hol _).comp _ (panel_hol false x)).differentiableAt (by simp))
      ((swap23_hol _).differentiableAt (by simp)),swap23_jac,
      jac_chain ((panel_hol false x).differentiableAt (by simp))
        ((mulLast_hol _).differentiableAt (by simp)),mulLast_jac,he,panel_base]
    simp

namespace Angle
variable {S : Six} (θ : Angle S) (D : S.Disc 5)

def face (i : Bool) := θ.torus D ∘ panel i
def dens (i : Bool) (x : ComplexModel) :=
  (if i then (1 : ℂ) else -1) * D.u (node x) * 19 / (Sheet.kappa ^ 2 * x 2)

theorem dens_hol (i) {x} (hx : node x ∈ Metric.ball 0 D.r) (hz : x 2 ≠ 0) :
    ContDiffAt ℂ ω (dens D i) x :=
  ((contDiffAt_const.mul ((D.hol _ hx).2.2.1.contDiffAt.comp x (node_hol x))).mul
    contDiffAt_const).div (contDiffAt_const.mul (ev_hol 2 x))
      (mul_ne_zero (pow_ne_zero _ Sheet.kappa_ne) hz)

theorem dens_ne (i) {x} (hx : node x ∈ Metric.ball 0 D.r) (hz : x 2 ≠ 0) :
    dens D i x ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by split <;> norm_num)
    (D.hol _ hx).2.2.2.1) (by norm_num)) (mul_ne_zero (pow_ne_zero _ Sheet.kappa_ne) hz)

theorem panel_change (i) {x} (hn : node x ≠ 0) (hz : x 2 ≠ 0) :
    Change (θ.face D i) (θ.torus D) (dens D i) (torCoeff D) x (panel i x) := by
  refine ⟨panel i,rfl,panel_hol _ _,EventuallyEq.rfl,?_⟩
  rw [panel_jac]
  have hk := Sheet.kappa_ne
  have hx := (node_ne hn).1
  cases i <;> simp [panel,dens,torCoeff] <;> field_simp

theorem face_fits (i) {x} (hx : node x ∈ Metric.ball 0 D.r) (hn : node x ≠ 0)
    (hz : x 2 ≠ 0) : S.Fits (θ.face D i) (dens D i) x := by
  obtain ⟨h₁,h₂⟩ := panel_ne i hn hz
  apply (θ.torus_fits D (x := panel i x) (by rwa [panel_base]) (by rwa [panel_base]) h₁ h₂).pre
  exact θ.panel_change D i hn hz

def patch (i : Bool) : Patch S.Regular where
  domain := (node ⁻¹' Metric.ball 0 D.r) ∩ {x | x 2 ≠ 0}
  live := {x | node x ≠ 0}
  param := θ.face D i
  coeff := dens D i
  isOpen := (Metric.isOpen_ball.preimage node_cont).inter (isOpen_ne_fun (ev_cont 2) continuous_const)
  live_open := isOpen_ne_fun node_cont continuous_const
  dense x _ := node_frequently x
  hol _ hx := dens_hol D i hx.1 hx.2
  unit _ hx := dens_ne D i hx.1 hx.2

theorem regular_overlap (i j) : (θ.patch D i).RegularOverlap (θ.patch D j) := by
  intro x hx y hy h
  have hf := θ.face_fits D i hx.1 h.1 hx.2
  have hg := θ.face_fits D j hy.1 h.2.1 hy.2
  have hn := (θ.patch D j).unit _ hy
  exact ⟨hf.change hg hn h.2.2,hg.local_map hn⟩

theorem face_base (i) {x} (hx : x ∈ (θ.patch D i).domain) (hn : node x ≠ 0) :
    S.baseT (θ.face D i x) = D.φ (node x) ∧ S.baseX (θ.face D i x) ≠ 0 := by
  rw [face,Function.comp_apply,torus,panel_base]
  exact D.point_base hx.1 hn _

theorem face_base_eq (i j) {x y} (hx : x ∈ (θ.patch D i).domain)
    (hy : y ∈ (θ.patch D j).domain) (h : (θ.patch D i).Over (θ.patch D j) (x,y)) :
    node x = node y := by
  apply D.inj hx.1 hy.1
  rw [← (θ.face_base D i hx h.1).1,← (θ.face_base D j hy h.2.1).1]
  exact congrArg S.baseT h.2.2

theorem same_node (i j) {x y} (hx : x ∈ (θ.patch D i).domain)
    (hy : y ∈ (θ.patch D j).domain) (h : (θ.patch D i).Meets (θ.patch D j) x y) :
    node x = node y := by
  refine tendsto_nhds_unique_of_frequently_eq ((node_cont.comp continuous_fst).tendsto (x,y))
    ((node_cont.comp continuous_snd).tendsto (x,y)) (h.mp ?_)
  filter_upwards [((θ.patch D i).isOpen.prod (θ.patch D j).isOpen).eventually_mem
    (show (x,y) ∈ _ ×ˢ _ from ⟨hx,hy⟩)] with p hp ho
  exact θ.face_base_eq D i j hp.1 hp.2 ho

end Angle
end Wide

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Wide.panel_jac
#print axioms S3xS3.Analysis.Wide.Angle.face_fits
#print axioms S3xS3.Analysis.Wide.Angle.regular_overlap
#print axioms S3xS3.Analysis.Wide.Angle.same_node
