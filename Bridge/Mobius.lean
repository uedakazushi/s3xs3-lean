module
public import Frames
public import Continuation

/-! Complex coordinates for precomposition, the automorphy factor and high
half-planes. We use the actual lift in SL, including its sign. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

def mob (g : ModularMatrix) (w : ℂ) : ℂ := ↑(g • ofComplex w : ℍ)
def topRow (g : ModularMatrix) (w : ℂ) : ℂ := (g.val 0 0 : ℂ) * w + g.val 0 1
def botRow (g : ModularMatrix) (w : ℂ) : ℂ := (g.val 1 0 : ℂ) * w + g.val 1 1
def slash (f : ℂ → ℂ) (g : ModularMatrix) (w : ℂ) := f (mob g w) / botRow g w ^ 3

theorem coe_of_mem {w : ℂ} (hw : w ∈ U) : (ofComplex w : ℂ) = w := by
  rw [ofComplex_apply_of_im_pos hw]

theorem coe_mem (z : ℍ) : (z : ℂ) ∈ U := z.im_pos

theorem complex_det (g : ModularMatrix) :
    (g.val 0 0 : ℂ) * g.val 1 1 - (g.val 0 1 : ℂ) * g.val 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

@[simp] theorem mob_coe (g : ModularMatrix) (z : ℍ) : mob g z = ↑(g • z : ℍ) := by
  rw [mob,ofComplex_apply]

theorem mob_maps (g : ModularMatrix) (w : ℂ) : mob g w ∈ U := (g • ofComplex w : ℍ).im_pos

theorem mob_mul (g h : ModularMatrix) (z : ℂ) : mob (g*h) z = mob g (mob h z) := by
  rw [mob,mul_smul,mob,mob,ofComplex_apply]

theorem botRow_ne (g : ModularMatrix) {w} (hw : w ∈ U) : botRow g w ≠ 0 := by
  have h : denom g (ofComplex w : ℂ) ≠ 0 := denom_ne_zero _ _
  rw [ModularGroup.denom_apply,coe_of_mem hw] at h
  exact h

theorem mob_eq_div (g : ModularMatrix) {w} (hw : w ∈ U) :
    mob g w = topRow g w / botRow g w := by
  rw [mob,coe_specialLinearGroup_apply,coe_of_mem hw]
  simp [topRow,botRow]

theorem mob_times (g : ModularMatrix) {w} (hw : w ∈ U) :
    mob g w * botRow g w = topRow g w := (eq_div_iff (botRow_ne g hw)).mp (mob_eq_div g hw)

theorem botRow_mul (g h : ModularMatrix) {w} (hw : w ∈ U) :
    botRow (g*h) w = botRow g (mob h w) * botRow h w := by
  change _ = ((g.val 1 0 : ℂ) * mob h w + g.val 1 1) * botRow h w
  rw [add_mul,mul_assoc,mob_times h hw]
  simp only [botRow,topRow,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  push_cast
  ring

theorem mob_deriv (g : ModularMatrix) {w} (hw : w ∈ U) :
    HasDerivAt (mob g) (1 / botRow g w ^ 2) w := by
  have ht : HasDerivAt (topRow g) (g.val 0 0 : ℂ) w := by
    simpa only [mul_one] using! ((hasDerivAt_id' w).const_mul (g.val 0 0 : ℂ)).add_const (g.val 0 1 : ℂ)
  have hb : HasDerivAt (botRow g) (g.val 1 0 : ℂ) w := by
    simpa only [mul_one] using! ((hasDerivAt_id' w).const_mul (g.val 1 0 : ℂ)).add_const (g.val 1 1 : ℂ)
  apply HasDerivAt.congr_of_eventuallyEq _ (show mob g =ᶠ[𝓝 w] topRow g / botRow g from
    (isOpen_upperHalfPlaneSet.eventually_mem hw).mono fun _ h => mob_eq_div g h)
  convert ht.div hb (botRow_ne g hw) using 1
  congr 1
  unfold topRow botRow
  linear_combination -complex_det g

theorem mob_analytic (g : ModularMatrix) : AnalyticOnNhd ℂ (mob g) U :=
  (show DifferentiableOn ℂ (mob g) U from fun _ hw =>
    (mob_deriv g hw).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_upperHalfPlaneSet

theorem botRow_analytic (g : ModularMatrix) (w) : AnalyticAt ℂ (botRow g) w :=
  (analyticAt_const.mul analyticAt_id).add analyticAt_const

theorem slash_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (g : ModularMatrix) :
    AnalyticOnNhd ℂ (slash f g) U := fun w hw =>
  ((hf _ (mob_maps g w)).comp (mob_analytic g w hw)).div
    ((botRow_analytic g w).pow _) (pow_ne_zero _ (botRow_ne g hw))

theorem slash_mul (f : ℂ → ℂ) (g h : ModularMatrix) {w} (hw : w ∈ U) :
    slash f (g*h) w = slash (slash f g) h w := by
  rw [slash,mob_mul,botRow_mul g h hw,mul_pow,← div_div]
  rfl


theorem botRow_T (n : ℕ) (w : ℂ) : botRow (ModularGroup.T ^ (n : ℤ)) w = 1 := by
  rw [botRow,ModularGroup.coe_T_zpow]
  simp

theorem mob_T (n : ℕ) {w : ℂ} (hw : w ∈ U) :
    mob (ModularGroup.T ^ (n : ℤ)) w = w+n := by
  rw [mob_eq_div _ hw,botRow_T]
  rw [topRow,ModularGroup.coe_T_zpow]
  simp

/-- Imaginary part tends to infinity without a restriction on the real part. -/
def high : Filter ℂ := comap Complex.im atTop

theorem high_iff {p : ℂ → Prop} :
    (∀ᶠ z in high, p z) ↔ ∃ b : ℝ, ∀ z : ℂ, b < z.im → p z := by
  rw [high,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun w hw => hb _ hw.le w rfl⟩
  · rintro ⟨b,hb⟩
    exact ⟨b+1,fun y hy w he => hb w (by rw [he]; exact lt_of_lt_of_le (lt_add_one b) hy)⟩

theorem high_gt (b : ℝ) : ∀ᶠ z in high, b < z.im :=
  high_iff.mpr ⟨b,fun _ hw => hw⟩

theorem high_mem : ∀ᶠ z in high, z ∈ U := high_gt 0

theorem high_nhds {p : ℂ → Prop} (hp : ∀ᶠ z in high, p z) : ∀ᶠ z in high, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨b,hb⟩ := high_iff.mp hp
  filter_upwards [high_gt b] with z hz
  exact ((isOpen_lt continuous_const Complex.continuous_im).eventually_mem hz).mono hb

theorem high_lift : Tendsto ofComplex high atImInfty := by
  rw [atImInfty,tendsto_comap_iff]
  exact (tendsto_comap : Tendsto Complex.im high atTop).congr'
    (high_mem.mono fun z hz => by change z.im = (ofComplex z : ℂ).im; rw [coe_of_mem hz])

theorem high_coe : Tendsto ((↑) : ℍ → ℂ) atImInfty high :=
  tendsto_comap_iff.mpr tendsto_comap

theorem high_add (a : ℝ) : Tendsto (fun z : ℂ => z + a) high high := by
  rw [high,tendsto_comap_iff]
  simpa [Function.comp_def] using
    (tendsto_comap : Tendsto Complex.im (comap Complex.im atTop) atTop)

instance : high.NeBot := high_coe.neBot

def rate (n : ℕ) : ℂ := Sheet.kappa / n
def nome (n : ℕ) (w : ℂ) := Complex.exp (rate n * w)

theorem rate_ne {n : ℕ} (hn : 0 < n) : rate n ≠ 0 :=
  div_ne_zero Sheet.kappa_ne (Nat.cast_ne_zero.mpr hn.ne')

theorem nome_ne (n : ℕ) (w : ℂ) : nome n w ≠ 0 := Complex.exp_ne_zero _

theorem nome_eq (n : ℕ) (z : ℍ) : nome n z = Sheet.q n z := by
  unfold nome rate Sheet.kappa Sheet.q Function.Periodic.qParam
  push_cast
  congr 1
  ring

theorem nome_zero {n : ℕ} (hn : 0 < n) : Tendsto (nome n) high (𝓝 0) := by
  refine ((Sheet.q_zero hn).comp high_lift).congr' ?_
  filter_upwards [high_mem] with z hz
  rw [Function.comp_apply,← nome_eq,coe_of_mem hz]

theorem nome_period {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ∈ U) :
    nome n (w + n) = nome n w := by
  have he := Sheet.q_period hn (ofComplex w)
  simpa only [← nome_eq,coe_vadd,Complex.ofReal_natCast,coe_of_mem hw,add_comm] using he

theorem nome_deriv (n : ℕ) (w : ℂ) :
    HasDerivAt (nome n) (rate n * nome n w) w := by
  rw [mul_comm]
  simpa only [mul_one] using! ((hasDerivAt_id' w).const_mul (rate n)).cexp

theorem nome_analytic (n) (w) : AnalyticAt ℂ (nome n) w :=
  (analyticAt_const.mul analyticAt_id).cexp


theorem eqOn_of_high {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : f =ᶠ[high] g) : EqOn f g U := by
  obtain ⟨z,hz,h⟩ := (high_mem.and (high_nhds he)).exists
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_im_gt 0).isPreconnected hz h

/-- The sign can be chosen once on a high half-plane. -/
theorem high_sign {f g : ℂ → ℂ}
    (hf : ∀ᶠ z in high, AnalyticAt ℂ f z) (hg : ∀ᶠ z in high, AnalyticAt ℂ g z)
    (hn : ∀ᶠ z in high, f z ≠ 0) (hs : ∀ᶠ z in high, f z ^ 2 = g z ^ 2) :
    f =ᶠ[high] g ∨ f =ᶠ[high] -g := by
  obtain ⟨b,hb⟩ := high_iff.mp (hf.and hg)
  let V := {z : ℂ | b < z.im}
  have hF : AnalyticOnNhd ℂ f V := fun w hw => (hb w hw).1
  have hG : AnalyticOnNhd ℂ g V := fun w hw => (hb w hw).2
  obtain ⟨z,hz,hnz,hzs⟩ := ((high_gt b).and (hn.and (high_nhds hs))).exists
  have hc := (convex_halfSpace_im_gt b).isPreconnected
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzs.self_of_nhds with he|he
  · left
    have hne : f z + g z ≠ 0 := by rw [← he,← two_mul]; exact mul_ne_zero two_ne_zero hnz
    have h' : f =ᶠ[𝓝 z] g := by
      filter_upwards [hzs,((hb z hz).1.continuousAt.add (hb z hz).2.continuousAt).eventually_ne
        hne] with w hw hne'
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hw).resolve_right
        (fun e => hne' (by rw [Pi.add_apply,e,neg_add_cancel]))
    exact (high_gt b).mono fun _ hw => hF.eqOn_of_preconnected_of_eventuallyEq hG hc hz h' hw
  · right
    have hne : f z - g z ≠ 0 := by
      rw [show g z = -f z from by rw [he,neg_neg],sub_neg_eq_add,← two_mul]
      exact mul_ne_zero two_ne_zero hnz
    have h' : f =ᶠ[𝓝 z] -g := by
      filter_upwards [hzs,((hb z hz).1.continuousAt.sub (hb z hz).2.continuousAt).eventually_ne
        hne] with w hw hne'
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hw).resolve_left (fun e => hne' (sub_eq_zero.mpr e))
    exact (high_gt b).mono fun _ hw => hF.eqOn_of_preconnected_of_eventuallyEq hG.neg hc hz h' hw


/-- A holomorphic Fourier expansion in a frame entails invariance with
the positive unipotent sign in the original coordinate. -/
theorem weight_of_period {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {g a : ModularMatrix} {n : ℕ} (hg : a*g = g*ModularGroup.T^(n : ℤ))
    (hp : ∀ᶠ w in high, slash f g (w+n) = slash f g w) :
    ∀ z ∈ U, f (mob a z) = f z * botRow a z ^ 3 := by
  have he : slash f (a*g) =ᶠ[high] slash f g := by
    filter_upwards [hp,high_mem] with w h hw
    rw [hg,slash_mul _ _ _ hw]
    change slash f g (mob (ModularGroup.T ^ (n : ℤ)) w) /
      botRow (ModularGroup.T ^ (n : ℤ)) w ^ 3 = slash f g w
    rw [mob_T _ hw,botRow_T,h,one_pow,div_one]
  have heq := eqOn_of_high (slash_analytic hf _) (slash_analytic hf _) he
  intro z hz
  let w := mob g⁻¹ z
  have hw : w ∈ U := mob_maps _ _
  have hw' : mob g w = z := by
    dsimp only [w]
    rw [← mob_mul,mul_inv_cancel,mob,one_smul,coe_of_mem hz]
  have h := heq hw
  rw [slash_mul f a g hw] at h
  change slash f a (mob g w) / botRow g w ^ 3 = f (mob g w) / botRow g w ^ 3 at h
  rw [hw'] at h
  exact (div_eq_iff (pow_ne_zero _ (botRow_ne a hz))).mp
    ((div_left_inj' (pow_ne_zero _ (botRow_ne g hw))).mp h)

end S3xS3.Analysis

#print axioms S3xS3.Analysis.mob_deriv
#print axioms S3xS3.Analysis.high_sign
#print axioms S3xS3.Analysis.weight_of_period
