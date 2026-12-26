module
public import SheetAction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import TauCeti.Analysis.Complex.BranchLogRoot
import Mathlib.Algebra.Polynomial.Reverse

/-! Local parameters on the branches above the modular cusp. -/

@[expose] public section
noncomputable section
namespace S3xS3.Analysis.Sheet
open Decagon.Belyi SphereSixComplex.Periods Filter Set Function.Periodic
open UpperHalfPlane hiding J
open scoped Topology Manifold
local notation "j" => normalizedModularJCoordinate

theorem high_connected (b : ℝ) : IsPreconnected {z : ℍ | b < z.im} := by
  rw [← isEmbedding_coe.isInducing.isPreconnected_image]
  have he : UpperHalfPlane.coe '' {z : ℍ | b < z.im} = {w : ℂ | max 0 b < w.im} := by
    ext w
    constructor
    · rintro ⟨z,h,rfl⟩
      exact max_lt z.im_pos h
    · intro h
      change max 0 b < w.im at h
      exact ⟨⟨w, (max_lt_iff.mp h).1⟩,(max_lt_iff.mp h).2,rfl⟩
  rw [he]
  exact (convex_halfSpace_im_gt _).isPreconnected

theorem high_eventually (b : ℝ) : ∀ᶠ z : ℍ in atImInfty, b < z.im :=
  (atImInfty_mem _).mpr ⟨b+1,fun _ h => lt_of_lt_of_le (lt_add_one b) h⟩

theorem high_regular : ∀ᶠ z in atImInfty, j z ∈ regular := by
  have ht : Tendsto (fun z => ‖j z‖) atImInfty atTop :=
    uniformization.cusp.norm_coordinate_tendsto_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with z hz
  rw [regular_iff]
  constructor <;> intro h <;> norm_num [h] at hz

/-- A continuous branch on a high half-plane necessarily comes from
one global sheet. No boundary identification is made by a choice of path. -/
theorem sheet_of_germ {g : ℍ → ℂ}
    (hg : ∀ᶠ z in atImInfty, ContinuousAt g z)
    (he : ∀ᶠ z in atImInfty, J (g z) = j z) :
    ∃ F : Sheet, F.x =ᶠ[atImInfty] g := by
  obtain ⟨b,hb⟩ := (atImInfty_mem _).mp ((hg.and he).and high_regular)
  let V := {z : ℍ | b < z.im}
  have H (z : ℍ) (hz : z ∈ V) : (ContinuousAt g z ∧ J (g z) = j z) ∧ j z ∈ regular :=
    hb z (le_of_lt hz)
  obtain ⟨z,hz⟩ := (high_eventually b).exists
  obtain ⟨F,hF⟩ := (atRegular z (H z hz).2).surjective ⟨g z,(H z hz).1.2⟩
  have h0 : F.x z = g z := congrArg Subtype.val hF
  let u : V → J ⁻¹' regular := fun t => ⟨F.x t, by
    rw [mem_preimage,F.j_eq]; exact (H _ t.2).2⟩
  let v : V → J ⁻¹' regular := fun t => ⟨g t, by
    rw [mem_preimage,(H _ t.2).1.2]; exact (H _ t.2).2⟩
  have hu : Continuous u := (F.continuous_x.comp continuous_subtype_val).subtype_mk _
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn g V from fun t ht => (H t ht).1.1.continuousWithinAt)).subtype_mk _
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp (high_connected b)
  have heq : u = v := regular_covering.isCoveringMap_restrictPreimage.eq_of_comp_eq hu hv
    (funext fun t => Subtype.ext ((F.j_eq t).trans (H _ t.2).1.2.symm)) ⟨z,hz⟩ (Subtype.ext h0)
  refine ⟨F,?_⟩
  filter_upwards [high_eventually b] with t ht
  exact congrArg Subtype.val (congrFun heq ⟨t,ht⟩)

def q (n : ℕ) (z : ℍ) := qParam n z

theorem q_ne (n : ℕ) (z : ℍ) : q n z ≠ 0 := qParam_ne_zero _
theorem q_zero {n : ℕ} (hn : 0 < n) : Tendsto (q n) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (Nat.cast_pos.mpr hn)
theorem q_continuous (n : ℕ) : Continuous (q n) := by unfold q qParam; fun_prop

theorem q_pow {n : ℕ} (hn : 0 < n) (z : ℍ) : q n z ^ n = q 1 z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [q,qParam,← Complex.exp_nat_mul, Complex.ofReal_natCast,Nat.cast_one,
    Complex.ofReal_one,div_one]
  congr 1
  field_simp

theorem q_period {n : ℕ} (hn : 0 < n) (z : ℍ) :
    q n ((n : ℝ) +ᵥ z) = q n z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [q,qParam,coe_vadd,Complex.ofReal_natCast]
  apply Eq.trans _ (Complex.exp_periodic _)
  congr 1
  field_simp
  ring

theorem translate_infty (a : ℝ) : Tendsto (fun z : ℍ => a +ᵥ z) atImInfty atImInfty := by
  rw [atImInfty,tendsto_comap_iff]
  simpa [Function.comp_def] using (tendsto_comap : Tendsto im (comap im atTop) atTop)

/-- A regular parameter of the compactified pencil on a sheet, expressed
in the reciprocal coordinate, so all six omitted values are finite. -/
def Chart (F : Sheet) (n : ℕ) (a : ℂ) : Prop :=
  ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = a ∧ deriv φ 0 ≠ 0 ∧
    ∀ᶠ z in atImInfty, (F.x z)⁻¹ = φ (q n z) ∧ F.x z ≠ 0

theorem Chart.limit {F : Sheet} {n : ℕ} {a : ℂ} (h : F.Chart n a) (hn : 0 < n) :
    Tendsto (fun z => (F.x z)⁻¹) atImInfty (𝓝 a) := by
  obtain ⟨φ,hφ,h0,_,he⟩ := h
  rw [← h0]
  exact (hφ.continuousAt.tendsto.comp (q_zero hn)).congr' (he.mono fun _ H => H.1.symm)

theorem Chart.fixed {F : Sheet} {n : ℕ} {a : ℂ} (h : F.Chart n a) (hn : 0 < n) :
    F.act (ModularGroup.T ^ (n : ℤ)) = F := by
  obtain ⟨φ,_,_,_,he⟩ := h
  obtain ⟨z,hz,hz',hr⟩ := (he.and (((translate_infty n).eventually he).and high_regular)).exists
  apply ext_x hr
  rw [x_act,modular_T_zpow_smul,Int.cast_natCast]
  apply inv_injective
  exact hz'.1.trans ((congrArg φ (q_period hn z)).trans hz.1.symm)

theorem local_inverse {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) (hd : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f a) ∧ g (f a) = a ∧ deriv g (f a) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (f a), f (g w) = w := by
  refine ⟨_,ha.analyticAt_localInverse hd, ?_,?_,ha.hasStrictDerivAt.eventually_right_inverse hd⟩
  · exact HasStrictFDerivAt.localInverse_apply_image ..
  · rw [(ha.hasStrictDerivAt.to_localInverse hd).hasDerivAt.deriv]
    exact inv_ne_zero hd

def cuspJ (w : ℂ) := w * uniformization.cusp.cuspUnit w

theorem cusp_unit : AnalyticAt ℂ uniformization.cusp.cuspUnit 0 := by
  let C := uniformization.cusp
  have hd : DifferentiableOn ℂ C.cuspUnit (Metric.ball 0 C.cuspRadius) := fun z hz =>
    (mdifferentiableAt_iff_differentiableAt.mp (C.cuspUnit_holomorphic z hz)).differentiableWithinAt
  exact hd.analyticOnNhd Metric.isOpen_ball _ (Metric.mem_ball_self C.cuspRadius_pos)

theorem cuspJ_analytic : AnalyticAt ℂ cuspJ 0 := analyticAt_id.mul cusp_unit
@[simp] theorem cuspJ_zero : cuspJ 0 = 0 := zero_mul _
theorem cuspJ_deriv : deriv cuspJ 0 ≠ 0 := by
  have h := ((hasDerivAt_id (0:ℂ)).mul cusp_unit.differentiableAt.hasDerivAt).deriv
  simpa [show id * uniformization.cusp.cuspUnit = cuspJ from rfl]
    using h.trans_ne (by simpa using uniformization.cusp.cuspUnit_zero_ne :
      1 * uniformization.cusp.cuspUnit 0 + id (0:ℂ) * deriv uniformization.cusp.cuspUnit 0 ≠ 0)

theorem cuspJ_eq : ∀ᶠ z in atImInfty, (j z)⁻¹ = cuspJ (q 1 z) := by
  have h : ∀ᶠ z in atImInfty, (j z)⁻¹ = cuspJ (modularCuspQ z) :=
    uniformization.cusp.reciprocal_factorization
  simpa [q,modularCuspQ] using h

theorem analytic_eval (p : Polynomial ℂ) (x : ℂ) :
    AnalyticAt ℂ (fun u => p.eval u) x :=
  p.differentiable.differentiableOn.analyticOnNhd isOpen_univ x trivial

def reciprocal (x : ℂ) := Q.eval x / P.eval x

theorem reciprocal_eq (x : ℂ) : reciprocal x = (J x)⁻¹ := by simp [reciprocal,J]

theorem reciprocal_simple {a : ℂ} (ha : D.eval a = 0) :
    AnalyticAt ℂ reciprocal a ∧ reciprocal a = 0 ∧ deriv reciprocal a ≠ 0 := by
  obtain ⟨hd,hA,hB⟩ := simple_D ha
  have hp : P.eval a ≠ 0 := by rw [eval_P]; simp [hA]
  have hq : Q.eval a = 0 := by simp [Q,ha]
  have hq' : (Polynomial.derivative Q).eval a ≠ 0 := by
    simp [Q,Polynomial.derivative_mul,hd]
  refine ⟨(analytic_eval Q a).div (analytic_eval P a) hp,by simp [reciprocal,hq],?_⟩
  have h : HasDerivAt reciprocal _ a := (Q.hasDerivAt a).div (P.hasDerivAt a) hp
  rw [h.deriv]
  simp [hq,hp,hq']

/-- Every finite pole gives a genuine analytic branch at the cusp. -/
theorem chart_one (i : Fin 5) : ∃ F : Sheet, F.Chart 1 (poles i).val⁻¹ := by
  let a := (poles i).val
  obtain ⟨ha,h0,hd⟩ := reciprocal_simple (show D.eval a = 0 from (poles i).2)
  have hi := local_inverse ha hd
  rw [h0] at hi
  obtain ⟨g,hg,hg0,hgd,he⟩ := hi
  let u := g ∘ cuspJ
  have hu : AnalyticAt ℂ u 0 := (show AnalyticAt ℂ g (cuspJ 0) by simpa).comp cuspJ_analytic
  have hu₀ : u 0 = a := by simp [u,hg0]
  have hn : u 0 ≠ 0 := hu₀.trans_ne (pole_ne i)
  have hu' : deriv u 0 ≠ 0 := by
    have hdg : DifferentiableAt ℂ g (cuspJ 0) := by simpa using hg.differentiableAt
    rw [show u = g ∘ cuspJ from rfl,deriv_comp _ hdg cuspJ_analytic.differentiableAt,cuspJ_zero]
    exact mul_ne_zero hgd cuspJ_deriv
  have hc : Tendsto (cuspJ ∘ q 1) atImInfty (𝓝 0) := by
    simpa using cuspJ_analytic.continuousAt.tendsto.comp (q_zero (n := 1) one_pos)
  have ht := q_zero (n := 1) one_pos
  have hcu : ∀ᶠ z in atImInfty, ContinuousAt (u ∘ q 1) z := by
    filter_upwards [ht.eventually hu.eventually_analyticAt] with z hz
    exact hz.continuousAt.comp (q_continuous 1).continuousAt
  have hje : ∀ᶠ z in atImInfty, J ((u ∘ q 1) z) = j z := by
    filter_upwards [hc.eventually he,cuspJ_eq] with z hz hz'
    exact inv_injective ((reciprocal_eq _).symm.trans (hz.trans hz'.symm))
  obtain ⟨F,hF⟩ := sheet_of_germ hcu hje
  refine ⟨F,u⁻¹,hu.inv hn,congrArg Inv.inv hu₀,?_,?_⟩
  · rw [deriv_inv'' hu.differentiableAt hn]
    simp [hn,hu']
  filter_upwards [hF,ht.eventually (hu.continuousAt.eventually_ne hn)] with z hz hn'
  exact ⟨congrArg Inv.inv hz,hz.trans_ne hn'⟩

theorem five_fixed : ∃ f : Fin 5 → Sheet, Function.Injective f ∧
    (∀ i, rot (mate (f i)) = f i) ∧ (∀ i, (f i).Chart 1 (poles i).val⁻¹) := by
  choose f hf using chart_one
  refine ⟨f,?_,?_,hf⟩
  · intro i k he
    have h := (hf i).limit one_pos
    rw [he] at h
    exact poles.injective (Subtype.ext (inv_injective
      (tendsto_nhds_unique h ((hf k).limit one_pos))))
  · intro i
    have h : (f i).act ModularGroup.T = f i := by simpa using (hf i).fixed one_pos
    rw [turn]
    exact (congrArg (fun F : Sheet => F.act ModularGroup.T⁻¹) h.symm).trans
      ((f i).act_cancel _)

/-- The unit left after removing the pole of order nineteen at infinity. -/
def reverseUnit (u : ℂ) := Q.reverse.eval u / P.reverse.eval u

theorem reverse_unit : AnalyticAt ℂ reverseUnit 0 ∧ reverseUnit 0 ≠ 0 := by
  have hp : P.reverse.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse,Polynomial.leadingCoeff_ne_zero]
    intro h
    have := degree_P
    simp [h] at this
  have hq : Q.reverse.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse,Polynomial.leadingCoeff_ne_zero]
    intro h
    have := degree_Q
    simp [h] at this
  exact ⟨(analytic_eval _ _).div (analytic_eval _ _) hp,div_ne_zero hq hp⟩

theorem reciprocal_infty {u : ℂ} (hu : u ≠ 0) :
    reciprocal u⁻¹ = u^19 * reverseUnit u := by
  have he (p : Polynomial ℂ) :
      p.reverse.eval u * u⁻¹ ^ p.natDegree = p.eval u⁻¹ := by
    let _ := invertibleOfNonzero (inv_ne_zero hu)
    simpa only [invOf_eq_inv,inv_inv,Polynomial.eval₂_id] using
      Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) u⁻¹ p
  rw [reciprocal,← he Q,← he P,degree_P,degree_Q,reverseUnit]
  simp only [div_eq_mul_inv, mul_inv_rev,inv_pow,inv_inv]
  calc
    _ = (u^19 * (u^5 * (u^5)⁻¹)) * (Q.reverse.eval u * (P.reverse.eval u)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hu),mul_one]

/-- Take the local root of a unit and multiply it by the coordinate. -/
theorem power_coordinate {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t 0 ∧ t 0 = 0 ∧ deriv t 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 (0:ℂ), t u ^ n = u ^ n * g u := by
  obtain ⟨v,hv,he⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hg hn.ne').mpr
    (by rw [hg.analyticOrderAt_eq_zero.mpr h0]; exact dvd_zero _)
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply h0
    rw [he.self_of_nhds,h,zero_pow hn.ne']
  refine ⟨id * v,analyticAt_id.mul hv,zero_mul _,?_,?_⟩
  · rw [((hasDerivAt_id _).mul hv.differentiableAt.hasDerivAt).deriv]
    simpa using hv0
  filter_upwards [he] with u hu
  simp [hu,mul_pow]

/-- Extract the two nineteenth roots locally and compose with a local inverse.
The resulting function is a parameter, including at zero. -/
theorem wide_parameter :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0:ℂ), φ w ^ 19 * reverseUnit (φ w) = cuspJ (w ^ 19) := by
  obtain ⟨u,hu,hu0,hud,hue⟩ := power_coordinate reverse_unit.1 reverse_unit.2 (by decide : 0 < 19)
  have hA : AnalyticAt ℂ (fun w => uniformization.cusp.cuspUnit (w ^ 19)) 0 :=
    (show AnalyticAt ℂ uniformization.cusp.cuspUnit ((id : ℂ → ℂ) 0 ^ 19) by
      simpa using cusp_unit).comp (f := (id : ℂ → ℂ) ^ 19) (x := 0) (analyticAt_id.pow 19)
  obtain ⟨v,hv,hv0,hvd,hve⟩ :=
    power_coordinate hA (by simpa using uniformization.cusp.cuspUnit_zero_ne) (by decide : 0 < 19)
  have hi := local_inverse hu hud
  rw [hu0] at hi
  obtain ⟨g,hg,hg0,hgd,hge⟩ := hi
  have hgv : AnalyticAt ℂ g (v 0) := hv0.symm ▸ hg
  have hφ := hgv.comp hv
  have hz : (g ∘ v) 0 = 0 := by rw [Function.comp_apply,hv0,hg0]
  refine ⟨g ∘ v,hφ,hz,?_,?_⟩
  · rw [deriv_comp _ hgv.differentiableAt hv.differentiableAt,hv0]
    exact mul_ne_zero hgd hvd
  have h₁ := hv.continuousAt.tendsto
  rw [hv0] at h₁
  have h₂ := hφ.continuousAt.tendsto
  rw [hz] at h₂
  filter_upwards [h₁.eventually hge,h₂.eventually hue,hve] with w hw hw' h
  rw [← hw',Function.comp_apply,hw,h]
  rfl

theorem chart_wide : ∃ F : Sheet, F.Chart 19 0 := by
  obtain ⟨φ,hφ,h0,hd,he⟩ := wide_parameter
  have ht := q_zero (by decide : 0 < 19)
  have hu : ∀ᶠ z in atImInfty, φ (q 19 z) ^ 19 * reverseUnit (φ (q 19 z)) = (j z)⁻¹ := by
    filter_upwards [ht.eventually he,cuspJ_eq] with z hz hz'
    rw [hz,q_pow (by decide),hz']
  have hn : ∀ᶠ z in atImInfty, φ (q 19 z) ≠ 0 := by
    filter_upwards [hu,high_regular] with z hz hr
    intro h
    apply inv_ne_zero (regular_iff.mp hr).1
    rw [← hz,h,zero_pow (by decide : 19 ≠ 0),zero_mul]
  let u := fun z => (φ (q 19 z))⁻¹
  have hc : ∀ᶠ z in atImInfty, ContinuousAt u z := by
    filter_upwards [ht.eventually hφ.eventually_analyticAt,hn] with z h h'
    exact (h.continuousAt.comp (q_continuous _).continuousAt).inv₀ h'
  have hj : ∀ᶠ z in atImInfty, J (u z) = j z := by
    filter_upwards [hu,hn] with z h h'
    apply inv_injective
    rw [← reciprocal_eq,show u z = _ from rfl,reciprocal_infty h',h]
  obtain ⟨F,hF⟩ := sheet_of_germ hc hj
  refine ⟨F,φ,hφ,h0,hd,?_⟩
  filter_upwards [hF,hn] with z h h'
  exact ⟨(congrArg Inv.inv h).trans (inv_inv _),h.trans_ne (inv_ne_zero h')⟩

theorem q_translate (n : ℕ) (a : ℝ) (z : ℍ) :
    q n (a +ᵥ z) = qParam n a * q n z := by
  simp only [q,qParam,coe_vadd,← Complex.exp_add]
  congr 1
  ring

theorem Chart.translate {F : Sheet} {n : ℕ} {a : ℂ} (h : F.Chart n a) (k : ℤ) :
    (F.act (ModularGroup.T ^ k)).Chart n a := by
  obtain ⟨φ,hφ,h0,hd,he⟩ := h
  let c := qParam n (k : ℝ)
  have hc : c ≠ 0 := qParam_ne_zero _
  let m := fun x : ℂ => c*x
  have hm : HasDerivAt m c 0 := by simpa [m] using (hasDerivAt_id (0:ℂ)).const_mul c
  have hm0 : m 0 = 0 := mul_zero _
  have hφm : AnalyticAt ℂ φ (m 0) := by rwa [hm0]
  refine ⟨φ ∘ m,hφm.comp (analyticAt_const.mul analyticAt_id),by rwa [Function.comp_apply,hm0],?_,?_⟩
  · rw [deriv_comp _ hφm.differentiableAt hm.differentiableAt,hm0,hm.deriv]
    exact mul_ne_zero hd hc
  filter_upwards [(translate_infty k).eventually he] with z hz
  rw [x_act,modular_T_zpow_smul]
  exact ⟨hz.1.trans (congrArg φ (q_translate _ _ _)),hz.2⟩

end S3xS3.Analysis.Sheet

#print axioms S3xS3.Analysis.Sheet.chart_one
#print axioms S3xS3.Analysis.Sheet.five_fixed
#print axioms S3xS3.Analysis.Sheet.chart_wide
