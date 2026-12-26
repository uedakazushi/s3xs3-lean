module
public import WideTransitions

/-! A uniform reduction to compact ranges on one of two wide charts. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

namespace Wide

theorem strip {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ n : ℤ, 0 ≤ x - n*a ∧ x - n*a < a := by
  have hi := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x/a))
  have hl := (le_div_iff₀ ha).mp (Int.floor_le (x/a))
  exact ⟨⌊x/a⌋,by linarith,by linarith⟩

/-- A fundamental region with two strips. The widths of the two bounded
coordinate ranges are independent of the logarithm of the nome. -/
theorem strips {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (u v : ℝ) :
    ∃ l m : ℤ, let U' := u + l*d + m*a; let V' := v + l*d - m*b;
      (-a ≤ U' ∧ U' ≤ d ∧ 0 ≤ V' ∧ V' ≤ b) ∨
      (0 ≤ V' ∧ V' ≤ d+b ∧ d-a ≤ U' ∧ U' ≤ d) := by
  obtain ⟨n,h₁,h₂⟩ := strip (mul_pos (add_pos ha hb) hd) (b*u+a*v)
  let x := u + (↑(-n) : ℝ)*d
  let y := v + (↑(-n) : ℝ)*d
  have h : b*x+a*y = b*u+a*v - (n:ℝ)*((a+b)*d) := by
    unfold x y
    push_cast
    ring
  rw [← h] at h₁ h₂
  by_cases hc : b*x+a*y ≤ b*d
  · obtain ⟨m,h₃,h₄⟩ := strip hb y
    refine ⟨-n,m,Or.inl ⟨?_,?_,h₃,h₄.le⟩⟩
    · change -a ≤ x + ↑m*a
      apply le_of_mul_le_mul_left _ hb
      linear_combination h₁ + a*h₄
    · change x + ↑m*a ≤ d
      apply le_of_mul_le_mul_left _ hb
      linear_combination hc + a*h₃
  · obtain ⟨m,h₃,h₄⟩ := strip ha (d-x)
    change ¬ b*x+a*y ≤ b*d at hc
    refine ⟨-n,m,Or.inr ⟨?_,?_,?_,?_⟩⟩
    · change 0 ≤ y - ↑m*b
      apply le_of_mul_le_mul_left _ ha
      linear_combination le_of_not_ge hc + b*h₃
    · change y - ↑m*b ≤ d+b
      apply le_of_mul_le_mul_left _ ha
      linear_combination h₂ + b*h₄
    · change d-a ≤ x + ↑m*a
      linarith
    · change x + ↑m*a ≤ d
      linarith

/-- Negative log norm, additive on the multiplicative torus. -/
def height (z : ℂ) := -Real.log ‖z‖

theorem height_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : height (x*y) = height x + height y := by
  rw [height,height,height,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hy),neg_add]

theorem height_div {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : height (x/y) = height x - height y := by
  rw [height,height,height,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hy),neg_sub_neg,neg_sub]

theorem height_pow (x : ℂ) (n : ℤ) : height (x^n) = n * height x := by
  rw [height,height,norm_zpow,Real.log_zpow,mul_neg]

theorem height_pos {x : ℂ} (hx : x ≠ 0) (hh : ‖x‖ < 1) : 0 < height x :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx) hh)

theorem norm_le_of_height {x : ℂ} {r : ℝ} (hx : x ≠ 0) (hr : -r ≤ height x) :
    ‖x‖ ≤ Real.exp r := by
  rw [height,neg_le_neg_iff] at hr
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hx)).mp hr

theorem le_norm_of_height {x : ℂ} {r : ℝ} (hx : x ≠ 0) (hr : height x ≤ r) :
    Real.exp (-r) ≤ ‖x‖ := by
  rw [height,neg_le] at hr
  exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr hx)).mp hr


def rangeBox (R : ℝ) (x : ComplexModel) : Prop :=
  ‖x 0‖ ≤ Real.exp R ∧ ‖x 1‖ ≤ Real.exp R ∧ ‖x 2‖ ≤ Real.exp R ∧
    Real.exp (-R) ≤ ‖x 2‖

theorem height_move {q a x : ℂ} (hq : q ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) (l m : ℤ) :
    height (a^m*q^l*x) = height x + l*height q + m*height a := by
  rw [height_mul (mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hq)) hx,
    height_mul (zpow_ne_zero _ ha) (zpow_ne_zero _ hq),height_pow,height_pow]
  ring

theorem panel_range {q a b : ℂ} {R : ℝ} (hq : q ≠ 0) (hr : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : ‖a‖ < 1) (hb' : 1 < ‖b‖)
    (hRa : height a ≤ R) (hRb : -height b ≤ R)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ l m : ℤ, ∃ i u, node u = q ∧ rangeBox R u ∧
        panel i u 1 = a^m * q^l * x ∧ panel i u 2 = b^m * q^l * y := by
  have hd := height_pos hq hr
  have h₁ := height_pos ha ha'
  have h₂ : 0 < -height b := by rw [height,neg_neg]; exact Real.log_pos hb'
  obtain ⟨l,m,h⟩ := strips h₁ h₂ hd (height x) (height y)
  let X' := a^m*q^l*x
  let Y' := b^m*q^l*y
  have hx' : X' ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hq)) hx
  have hy' : Y' ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hb) (zpow_ne_zero _ hq)) hy
  dsimp only at h
  rw [mul_neg,sub_neg_eq_add,← height_move hq ha hx,← height_move hq hb hy] at h
  refine ⟨l,m,?_⟩
  rcases h with ⟨h₀,h₃,h₄,h₅⟩|⟨h₀,h₃,h₄,h₅⟩
  · refine ⟨false,triple X' (q/X') Y',mul_div_cancel₀ _ hx',?_,rfl,rfl⟩
    change ‖X'‖ ≤ _ ∧ ‖q/X'‖ ≤ _ ∧ ‖Y'‖ ≤ _ ∧ _ ≤ ‖Y'‖
    refine ⟨norm_le_of_height hx' ?_,norm_le_of_height (div_ne_zero hq hx') ?_,
      norm_le_of_height hy' ?_,le_norm_of_height hy' ?_⟩
    all_goals try rw [height_div hq hx']
    all_goals dsimp [X',Y'] at *; linarith
  · let u := triple Y' (q/Y') (X'/q)
    have he : node u = q := mul_div_cancel₀ _ hy'
    refine ⟨true,u,he,?_,?_,rfl⟩
    · change ‖Y'‖ ≤ _ ∧ ‖q/Y'‖ ≤ _ ∧ ‖X'/q‖ ≤ _ ∧ _ ≤ ‖X'/q‖
      refine ⟨norm_le_of_height hy' ?_,norm_le_of_height (div_ne_zero hq hy') ?_,
        norm_le_of_height (div_ne_zero hx' hq) ?_,le_norm_of_height (div_ne_zero hx' hq) ?_⟩
      all_goals try rw [height_div hq hy']
      all_goals try rw [height_div hx' hq]
      all_goals dsimp [X',Y'] at *; linarith
    · change node u * (X'/q) = X'
      rw [he,mul_div_cancel₀ _ hq]


namespace Angle

variable {S : Six} (θ : Angle S) (D : S.Disc 5)

def radius := max (height (θ.α 0)) (-height (θ.β 0)) + 1

theorem small_range :
    ∀ᶠ q in 𝓝 (0 : ℂ), ‖θ.α q‖ < 1 ∧ 1 < ‖θ.β q‖ ∧
      height (θ.α q) ≤ θ.radius ∧ -height (θ.β q) ≤ θ.radius := by
  have ha := θ.α_hol.continuousAt
  have hb := θ.β_hol.continuousAt
  have hu : ContinuousAt (height ∘ θ.α) 0 :=
    (ha.norm.log (norm_ne_zero_iff.mpr (θ.α_ne _))).neg
  have hv : ContinuousAt (fun q => -height (θ.β q)) 0 :=
    (hb.norm.log (norm_ne_zero_iff.mpr (θ.β_ne _))).neg.neg
  have h₁ : height (θ.α 0) < θ.radius := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have h₂ : -height (θ.β 0) < θ.radius := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  filter_upwards [ha.norm.eventually_lt continuousAt_const θ.small,
    continuousAt_const.eventually_lt hb.norm θ.large,hu.eventually_lt continuousAt_const h₁,
    hv.eventually_lt continuousAt_const h₂] with q h h' hq hq'
  exact ⟨h,h',hq.le,hq'.le⟩

def box : Set ComplexModel :=
  {u | rangeBox θ.radius u ∧ node u ∈ Metric.closedBall (0 : ℂ) (D.r/2)}

theorem box_compact : IsCompact (θ.box D) := by
  let r := Real.exp θ.radius
  have hc := ((S3xS3.Analysis.box_compact r r r).inter_right
    (isClosed_le (continuous_const (y := Real.exp (-θ.radius))) (ev_cont 2).norm)).inter_right
      ((Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := D.r/2)).preimage node_cont)
  convert! hc using 1
  ext u
  simp only [box,mem_ofPred_eq,rangeBox,mem_inter_iff,coordBox,mem_preimage,r,and_assoc]

theorem box_sub (i) : θ.box D ⊆ (θ.patch D i).domain := by
  intro x hx
  exact ⟨Metric.closedBall_subset_ball (half_lt_self D.pos) hx.2,
    norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hx.1.2.2.2)⟩

theorem reps :
    ∀ᶠ q in 𝓝 (0 : ℂ), q ≠ 0 → ∀ w : ℂ × ℂ, ∃ i x, x ∈ θ.box D ∧
      node x = q ∧ θ.face D i x = D.point q w := by
  filter_upwards [θ.small_range,Metric.closedBall_mem_nhds (0 : ℂ) (half_pos D.pos),
    Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q h hq hr hn w
  have hd : q ∈ Metric.ball (0 : ℂ) D.r := Metric.closedBall_subset_ball (half_lt_self D.pos) hq
  have hr' : ‖q‖ < 1 := by simpa using hr
  obtain ⟨l,m,i,x,he,hb,h₁,h₂⟩ := panel_range hn hr' (θ.α_ne q) (θ.β_ne q)
    h.1 h.2.1 h.2.2.1 h.2.2.2 (show X θ.j w.1 w.2 ≠ 0 from E_ne _)
      (show Y θ.j w.1 w.2 ≠ 0 from E_ne _)
  have hx : x ∈ θ.box D := ⟨hb,by rwa [he]⟩
  obtain ⟨hp,hp'⟩ := panel_ne i (show node x ≠ 0 by rwa [he]) (θ.box_sub D i hx).2
  refine ⟨i,x,hx,he,?_⟩
  rw [face,Function.comp_apply,torus,panel_base,he,eq_comm]
  let v := decode θ.j (panel i x 1) (panel i x 2)
  apply (θ.point_eq D hd hn w.1 w.2 v.1 v.2).mpr
  refine ⟨0,by constructor <;> decide,m,l,?_⟩
  unfold v
  rw [decode_first _ hp,decode_second _ hp',h₁,h₂]
  simp [A,B,phase]

end Angle

end Wide

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Wide.strips
#print axioms S3xS3.Analysis.Wide.panel_range
#print axioms S3xS3.Analysis.Wide.Angle.box_compact
#print axioms S3xS3.Analysis.Wide.Angle.reps
