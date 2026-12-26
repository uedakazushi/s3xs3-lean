module
public import SheetAction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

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

end S3xS3.Analysis.Sheet

#print axioms S3xS3.Analysis.Sheet.chart_one
#print axioms S3xS3.Analysis.Sheet.five_fixed
