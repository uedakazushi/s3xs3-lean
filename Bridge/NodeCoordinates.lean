module
public import CollarVolume
public import S3xS3.Gluing

/-! Common exponential, node, and vertical Jacobian calculations for the fillings. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

def E (z : ℂ) := Complex.exp (Sheet.kappa * z)
def L := liftNome 1

theorem E_nome (z : ℂ) : E z = nome 1 z := by simp [nome,rate,E]

theorem E_ne (z) : E z ≠ 0 := Complex.exp_ne_zero _

theorem E_add (x y) : E (x+y) = E x * E y := by
  rw [E,mul_add,Complex.exp_add]; rfl

theorem E_sub (x y) : E (x-y) = E x / E y := by
  rw [E,mul_sub,Complex.exp_sub]; rfl

@[simp] theorem E_zero : E 0 = 1 := by simp [E]
@[simp] theorem E_int (n : ℤ) : E n = 1 := by
  rw [E,mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem E_zsmul (n : ℤ) (z : ℂ) : E (n * z) = E z ^ n := by
  rw [E,E,← Complex.exp_int_mul]
  congr 1
  ring

theorem E_eq {x y} : E x = E y ↔ ∃ n : ℤ, x = y + n := by
  rw [E,E,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  rw [← mul_right_inj' Sheet.kappa_ne (b := x),mul_add,mul_comm _ (n : ℂ)]
  rfl

theorem E_L {x} (hx : x ≠ 0) : E (L x) = x := by
  rw [E_nome]
  exact nome_lift one_pos hx

theorem E_hol (z) : AnalyticAt ℂ E z := (analyticAt_const.mul analyticAt_id).cexp
theorem E_cont : Continuous E := continuous_iff_continuousAt.mpr fun z => (E_hol z).continuousAt

theorem E_deriv (z) : deriv E z = Sheet.kappa * E z := by
  exact (show HasDerivAt E (Sheet.kappa * E z) z by
    rw [mul_comm]
    simpa only [mul_one] using! ((hasDerivAt_id' z).const_mul Sheet.kappa).cexp).deriv

def node (x : ComplexModel) := x 0 * x 1
def nodeMap (x : ComplexModel) := triple (node x) (x 2) (x 0)

theorem node_hol (x) : ContDiffAt ℂ ω node x := (ev_hol 0 x).mul (ev_hol 1 x)
theorem node_cont : Continuous node := (ev_cont 0).mul (ev_cont 1)
theorem nodeMap_hol (x) : ContDiffAt ℂ ω nodeMap x :=
  triple_hol (node_hol x) (ev_hol 2 x) (ev_hol 0 x)

theorem nodeMap_jac (x) : jac nodeMap x = x 0 :=
  node_det ((nodeMap_hol x).differentiableAt (by simp)) (Eventually.of_forall fun _ => ⟨rfl,rfl,rfl⟩)

theorem node_ne {x} (h : node x ≠ 0) : x 0 ≠ 0 ∧ x 1 ≠ 0 := mul_ne_zero_iff.mp h

def vertical (f g : ℂ → ℂ) (a b c d : ℂ) (x : ComplexModel) :=
  triple (x 0) (f (a*x 1+b*x 2)) (g (c*x 1+d*x 2))

theorem vertical_hol {f g : ℂ → ℂ} {a b c d : ℂ} {x : ComplexModel}
    (hf : AnalyticAt ℂ f (a*x 1+b*x 2)) (hg : AnalyticAt ℂ g (c*x 1+d*x 2)) :
    ContDiffAt ℂ ω (vertical f g a b c d) x :=
  triple_hol (ev_hol 0 x)
    (hf.contDiffAt.comp x ((contDiffAt_const.mul (ev_hol 1 x)).add
      (contDiffAt_const.mul (ev_hol 2 x))))
    (hg.contDiffAt.comp x ((contDiffAt_const.mul (ev_hol 1 x)).add
      (contDiffAt_const.mul (ev_hol 2 x))))

private def pr (i : Fin 3) : ComplexModel →L[ℂ] ℂ := PiLp.proj 2 _ i

theorem vertical_jac (f g : ℂ → ℂ) (a b c d : ℂ) (x : ComplexModel)
    (hf : AnalyticAt ℂ f (a*x 1+b*x 2)) (hg : AnalyticAt ℂ g (c*x 1+d*x 2)) :
    jac (vertical f g a b c d) x =
      deriv f (a*x 1+b*x 2) * deriv g (c*x 1+d*x 2) * (a*d-b*c) := by
  let G := vertical f g a b c d
  let D := fderiv ℂ G x
  have hd : DifferentiableAt ℂ G x := (vertical_hol hf hg).differentiableAt (by simp)
  have h₀ (y : ComplexModel) : D y 0 = y 0 := by
    have h := ((pr 0).hasFDerivAt.comp x hd.hasFDerivAt).unique (pr 0).hasFDerivAt
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) h
  have h₁ (y : ComplexModel) : D y 1 =
      deriv f (a*x 1+b*x 2) * (a*y 1 + b*y 2) := by
    let l := a • pr 1 + b • pr 2
    have h := ((pr 1).hasFDerivAt.comp x hd.hasFDerivAt).unique
      (hf.differentiableAt.hasDerivAt.comp_hasFDerivAt x l.hasFDerivAt)
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) h
  have h₂ (y : ComplexModel) : D y 2 =
      deriv g (c*x 1+d*x 2) * (c*y 1 + d*y 2) := by
    let l := c • pr 1 + d • pr 2
    have h := ((pr 2).hasFDerivAt.comp x hd.hasFDerivAt).unique
      (hg.differentiableAt.hasDerivAt.comp_hasFDerivAt x l.hasFDerivAt)
    exact congrArg (fun L : ComplexModel →L[ℂ] ℂ => L y) h
  rw [jac,← coordinateVolume_on_columns]
  change volumeBasis.det (fun j => D (EuclideanSpace.single j 1)) = _
  rw [Module.Basis.det_apply,Matrix.det_fin_three]
  have e (i : Fin 3) (z : ComplexModel) : volumeBasis.repr z i = z i := rfl
  simp [Module.Basis.toMatrix_apply,e,h₀,h₁,h₂]
  ring


theorem triple_cont {X : Type*} [TopologicalSpace X] {a b c : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => triple (a x) (b x) (c x)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc)

theorem ev_frequently (x : ComplexModel) :
    ∃ᶠ y in 𝓝 x, y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ y 2 ≠ 0 := by
  let g := fun z : ℂ => triple (x 0+z) (x 1+z) (x 2+z)
  have h : Continuous g := triple_cont (continuous_const.add continuous_id)
    (continuous_const.add continuous_id) (continuous_const.add continuous_id)
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 x) := by
    simpa only [show g 0 = x by simp [g]] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have he (a : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a+z ≠ 0 := by
    by_cases ha : a = 0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [ha,zero_add]
      exact hz
    exact (((continuous_const.add continuous_id).continuousAt (x := (0 : ℂ))).eventually_ne
      (show a + id 0 ≠ 0 by simpa using ha)).filter_mono nhdsWithin_le_nhds
  exact ht.frequently ((he _).and ((he _).and (he _))).frequently

theorem node_frequently (x : ComplexModel) :
    ∃ᶠ y in 𝓝 x, node y ≠ 0 := (ev_frequently x).mono fun _ h => mul_ne_zero h.1 h.2.1

end S3xS3.Analysis

#print axioms S3xS3.Analysis.E_eq
#print axioms S3xS3.Analysis.nodeMap_jac
#print axioms S3xS3.Analysis.vertical_jac
#print axioms S3xS3.Analysis.node_frequently
