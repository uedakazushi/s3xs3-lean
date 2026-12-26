module
public import Mobius

/-! The cubic square root vanishes to order one in every cusp frame. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

def factors (u : ℂ) : ℂ := ∏ i, (u - Sheet.omitted i)

theorem factors_analytic (z : ℂ) : AnalyticAt ℂ factors z := by
  exact Finset.univ.analyticAt_fun_prod (𝕜 := ℂ) (f := fun i u => u - Sheet.omitted i)
    fun i _ => analyticAt_id.sub analyticAt_const

theorem cubic_apply (T : ℂ → ℂ) (z : ℂ) :
    cubic T Sheet.omitted z = (deriv T z)^3 / factors (T z) := by
  simp only [cubic,Pi.div_apply,Pi.pow_apply,Finset.prod_apply,Pi.add_apply,← sub_eq_add_neg,factors]

/-- The data supplied by the analytic square root theorem on the whole
upper half-plane. No transformation law or boundary value is a field. -/
structure Root (F : Sheet) (f : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ f U
  ne : ∀ z ∈ U, f z ≠ 0
  sq : ∀ z ∈ U, (fun w => f w ^ 2) =ᶠ[𝓝[≠] z] cubic F.coord⁻¹ Sheet.omitted

theorem Sheet.exists_root (F : Sheet) :
    ∃ f X Y H, Root F f ∧ PrimitiveData f X Y H := by
  obtain ⟨f,X,Y,H,hf,hn,he,hP⟩ := F.primitives
  exact ⟨f,X,Y,H,⟨hf,hn,he⟩,hP⟩

variable {F : Sheet} {f : ℂ → ℂ} {g : ModularMatrix} {n : ℕ}

theorem Root.square (R : Root F f) {z : ℂ} (hz : z ∈ U) (hx : F.coord z ≠ 0) :
    f z ^ 2 = (deriv F.coord⁻¹ z)^3 / factors (F.coord⁻¹ z) := by
  have ht : AnalyticAt ℂ F.coord⁻¹ z := (F.analytic_coord z hz).inv hx
  have hn : factors (F.coord⁻¹ z) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    cases i using Fin.cases with
    | zero => exact inv_ne_zero hx
    | succ i =>
      intro he
      have he' : F.coord z = (Sheet.poles i).val := inv_injective he
      exact F.avoid (ofComplex z)
        (by change Decagon.Belyi.D.eval (F.coord z) = 0; rw [he']; exact (Sheet.poles i).2)
  have he : (fun w => f w ^ 2) =ᶠ[𝓝[≠] z]
      (fun w => (deriv F.coord⁻¹ w)^3 / factors (F.coord⁻¹ w)) := by
    filter_upwards [R.sq z hz] with w hw
    exact hw.trans (cubic_apply _ _)
  have hc := (ht.deriv.continuousAt.pow 3).div
    ((factors_analytic _).continuousAt.comp ht.continuousAt) hn
  exact (((R.hol z hz).continuousAt.pow 2).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hc |>.mp he).eq_of_nhds

theorem simple_factor {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, φ z = z * u z := by
  have ho := hφ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd
  simpa only [sub_zero,pow_one,smul_eq_mul] using
    (hφ.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using ho)

theorem factor_simple {φ : ℂ → ℂ} {i} (hφ : AnalyticAt ℂ φ 0)
    (h0 : φ 0 = Sheet.omitted i) (hd : deriv φ 0 ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, factors (φ z) = z * u z := by
  have ha : AnalyticAt ℂ (fun t => φ t - Sheet.omitted i) 0 := hφ.sub analyticAt_const
  obtain ⟨v,hv,hn,he⟩ := simple_factor ha (sub_eq_zero.mpr h0)
    (by rw [(hφ.differentiableAt.hasDerivAt.sub_const _).deriv]; exact hd)
  let s := Finset.univ.erase i
  let w := fun z => ∏ j ∈ s, (φ z - Sheet.omitted j)
  have hw : AnalyticAt ℂ w 0 := s.analyticAt_fun_prod (f := fun j t => φ t - Sheet.omitted j)
    fun j _ => hφ.sub analyticAt_const
  have hw' : w 0 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [h0]
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (Sheet.distinct h.symm))
  refine ⟨v*w,hv.mul hw,mul_ne_zero hn hw',?_⟩
  filter_upwards [he] with z hz
  rw [factors,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hz,mul_assoc]
  rfl


theorem chart_high {a : ℂ} (h : (F.act g).Chart n a) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = a ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ z in high, F.coord⁻¹ (mob g z) = φ (nome n z) ∧ F.coord (mob g z) ≠ 0 := by
  obtain ⟨φ,hφ,h0,hd,h⟩ := h
  refine ⟨φ,hφ,h0,hd,?_⟩
  filter_upwards [high_lift.eventually h, high_mem] with z hz hzu
  simpa only [Sheet.coord,Pi.inv_apply,Function.comp_apply,mob,ofComplex_apply,Sheet.x_act,
    ← nome_eq,coe_of_mem hzu] using hz

theorem Root.square_frame (R : Root F f) (hn : 0 < n) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0)
    (he : ∀ᶠ z in high, F.coord⁻¹ (mob g z) = φ (nome n z) ∧ F.coord (mob g z) ≠ 0) :
    ∀ᶠ z in high, slash f g z ^ 2 =
      (deriv φ (nome n z) * (rate n * nome n z))^3 / factors (φ (nome n z)) := by
  filter_upwards [high_nhds he, high_mem, (nome_zero hn).eventually hφ.eventually_analyticAt]
    with z hz hzu ha
  obtain ⟨hT,hx⟩ := hz.self_of_nhds
  have h₁ := ((F.analytic_coord (mob g z) (mob_maps _ _)).inv hx).differentiableAt.hasDerivAt
  have h₂ := ha.differentiableAt.hasDerivAt.comp z (nome_deriv n z)
  have he' : (F.coord⁻¹ ∘ mob g) =ᶠ[𝓝 z] (φ ∘ nome n) := hz.mono fun _ hw => hw.1
  have hd := (h₁.comp z (mob_deriv g hzu)).unique (h₂.congr_of_eventuallyEq he')
  rw [slash,div_pow,R.square (mob_maps g z) hx,hT,← hd]
  ring

theorem analytic_unit_root {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, u z = v z ^ 2 := by
  obtain ⟨v,hv,he⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hu
    (show (2:ℕ) ≠ 0 by decide)).mpr (by rw [hu.analyticOrderAt_eq_zero.mpr hu0]; exact dvd_zero _)
  exact ⟨v,hv,fun h => hu0 (by rw [he.self_of_nhds,h]; simp),he⟩

/-- The q expansion in the actual cusp frame, including the sign of the
chosen square root on the entire upper half-plane. -/
def Expansion (f : ℂ → ℂ) (g : ModularMatrix) (n : ℕ) : Prop :=
  ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
    ∀ᶠ z in high, slash f g z = nome n z * v (nome n z)

theorem Root.expansion (R : Root F f) (hn : 0 < n) {i}
    (h : (F.act g).Chart n (Sheet.omitted i)) : Expansion f g n := by
  obtain ⟨φ,hφ,h0,hd,he⟩ := chart_high h
  obtain ⟨u,hu,hu0,huq⟩ := factor_simple hφ h0 hd
  let C := fun z => (deriv φ z * rate n)^3 / u z
  have hC : AnalyticAt ℂ C 0 := ((hφ.deriv.mul analyticAt_const).pow _).div hu hu0
  have hC0 : C 0 ≠ 0 := div_ne_zero (pow_ne_zero _ (mul_ne_zero hd (rate_ne hn))) hu0
  obtain ⟨v,hv,hv0,hvq⟩ := analytic_unit_root hC hC0
  let W := fun z => nome n z * v (nome n z)
  have hw : ∀ᶠ z in high, AnalyticAt ℂ W z := by
    filter_upwards [(nome_zero hn).eventually hv.eventually_analyticAt] with z hz
    exact (nome_analytic n z).mul (hz.comp (nome_analytic n z))
  have hs : ∀ᶠ z in high, slash f g z ^ 2 = W z ^ 2 := by
    filter_upwards [R.square_frame hn hφ he,(nome_zero hn).eventually huq,
      (nome_zero hn).eventually hvq, (nome_zero hn).eventually (hu.continuousAt.eventually_ne hu0)]
      with z hz h1 h2 hu'
    rw [hz,h1]
    dsimp only [W]
    rw [mul_pow (nome n z) (v _),← h2]
    dsimp only [C]
    have hne := nome_ne n z
    field_simp
  have hf : ∀ᶠ z in high, AnalyticAt ℂ (slash f g) z :=
    high_mem.mono fun _ hz => slash_analytic R.hol g _ hz
  have hn' : ∀ᶠ z in high, slash f g z ≠ 0 :=
    high_mem.mono fun z hz => div_ne_zero (R.ne _ (mob_maps _ _))
      (pow_ne_zero _ (botRow_ne g hz))
  rcases high_sign hf hw hn' hs with hpos|hneg
  · exact ⟨v,hv,hv0,hpos⟩
  · refine ⟨-v,hv.neg,neg_ne_zero.mpr hv0,?_⟩
    filter_upwards [hneg] with z hz
    rw [hz,Pi.neg_apply,Pi.neg_apply,mul_neg]


theorem Expansion.period (h : Expansion f g n) (hn : 0 < n) :
    ∀ᶠ z in high, slash f g (z+n) = slash f g z := by
  obtain ⟨v,_,_,he⟩ := h
  have ht : Tendsto (fun z : ℂ => z + n) high high := by simpa using high_add (n : ℝ)
  filter_upwards [high_mem,he,ht.eventually he] with z hz h₁ h₂
  rw [h₂,h₁,nome_period hn hz]

theorem Root.generator_weight {M : Marking} (R : Root M.base f) (j : Fin 6) :
    ∀ z ∈ U, f (mob (generator j) z) = f z * botRow (generator j) z ^ 3 :=
  weight_of_period R.hol (conjugate j)
    ((R.expansion (width_pos j) (M.parameter j)).period (width_pos j))

theorem Root.weight {M : Marking} (R : Root M.base f) {a : ModularMatrix} (ha : a ∈ Γ) :
    ∀ z ∈ U, f (mob a z) = f z * botRow a z ^ 3 := by
  induction ha using Subgroup.closure_induction with
  | mem _ hx => obtain ⟨j,rfl⟩ := hx; exact R.generator_weight j
  | one =>
    intro z hz
    simp [mob,coe_of_mem hz,botRow]
  | mul a b _ _ h k =>
    intro z hz
    rw [mob_mul,h _ (mob_maps _ _),k _ hz,botRow_mul _ _ hz,mul_pow]
    ring
  | inv a _ h =>
    intro z hz
    have he := h _ (mob_maps a⁻¹ z)
    rw [← mob_mul,mul_inv_cancel] at he
    have hb := botRow_mul a a⁻¹ hz
    rw [mul_inv_cancel] at hb
    rw [show mob 1 z = z by rw [mob,one_smul,coe_of_mem hz]] at he
    rw [he,mul_assoc,← mul_pow,← hb]
    simp [botRow]

theorem Root.minus_one {M : Marking} (R : Root M.base f) : (-1 : ModularMatrix) ∉ Γ := by
  intro h
  have he := R.weight h _ (coe_mem UpperHalfPlane.I)
  rw [mob_coe,ModularGroup.SL_neg_smul,one_smul] at he
  simp [botRow] at he
  exact R.ne _ (coe_mem UpperHalfPlane.I) (by change f Complex.I = 0; linear_combination he / 2)

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Root.expansion
#print axioms S3xS3.Analysis.Root.generator_weight
#print axioms S3xS3.Analysis.Root.weight
#print axioms S3xS3.Analysis.Root.minus_one
