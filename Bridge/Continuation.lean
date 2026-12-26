module
public import Primitives
public import S3xS3.Decagon.Period
public import S3xS3.Decagon.Family
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.MeanValue

/-! Derive the affine and central parabolic displacements from the limiting
values of the primitives. The weight-three transformation law and the cusp
limits are hypotheses. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open UpperHalfPlane Filter Decagon.Period
open scoped Topology
local notation "U" => upperHalfPlaneSet

private theorem eq_from_limit {u v : ℂ → ℂ} {Z : ℕ → ℂ} {L : ℂ}
    (hz : ∀ n, Z n ∈ U) (hu : Tendsto (u ∘ Z) atTop (𝓝 L))
    (hv : Tendsto (v ∘ Z) atTop (𝓝 L))
    (hd : ∀ z ∈ U, ∃ r, HasDerivAt u r z ∧ HasDerivAt v r z)
    (z : ℂ) (h : z ∈ U) : u z = v z := by
  have hh (w : ℂ) (hw : w ∈ U) : HasDerivAt (u-v) 0 w := by
    obtain ⟨_,h₁,h₂⟩ := hd w hw
    simpa using h₁.sub h₂
  have hc (k : ℕ) : u (Z k) - v (Z k) = u z - v z :=
    isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun w hw => (hh w hw).differentiableAt.differentiableWithinAt)
      (fun {w} hw => (hh w hw).deriv) (hz k) h
  have hlim : Tendsto (u ∘ Z - v ∘ Z) atTop (𝓝 (u z - v z)) :=
    (tendsto_const_nhds (x := u z - v z)).congr (fun k => (hc k).symm)
  exact sub_eq_zero.mp ((tendsto_nhds_unique hlim (hu.sub hv)).trans (sub_self L))

/-- At the cusp the primitive and its translate converge to the same limit. -/
def CommonLimit (g : ℂ → ℂ) (Z : ℕ → ℂ) (F : ℂ → ℂ) (x : ℂ) : Prop :=
  Tendsto (F ∘ Z) atTop (𝓝 x) ∧ Tendsto ((F ∘ g) ∘ Z) atTop (𝓝 x)

/-- Signed lift of a parabolic to the three primitive coordinates. The
translation coefficient is in units of the cusp width. -/
theorem PrimitiveData.continuation {f X Y H : ℂ → ℂ} (P : PrimitiveData f X Y H)
    {p q n : ℂ} {g : ℂ → ℂ} (hg : Set.MapsTo g U U)
    (hd : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (hm : ∀ z ∈ U, g z * (1 + q * (n * (p - q*z))) = z + p * (n * (p - q*z)))
    (hf : ∀ z ∈ U, f (g z) * deriv g z = f z * (1 + q * (n * (p - q*z))))
    {Z : ℕ → ℂ} (hz : ∀ k, Z k ∈ U) {a b c : ℂ}
    (hx : CommonLimit g Z X a) (hy : CommonLimit g Z Y b) (hh : CommonLimit g Z H c)
    (z : ℂ) (h : z ∈ U) :
    (X (g z),Y (g z),H (g z)) = step p q n (q*a-p*b) (X z,Y z,H z) := by
  let k := q*a-p*b
  let d := fun w => n * (p*Y w - q*X w + k)
  have hdlim : Tendsto (d ∘ Z) atTop (𝓝 0) := by
    have e : n * (p*b - q*a + k) = 0 := by unfold k; ring
    rw [← e]
    exact (((hy.1.const_mul p).sub (hx.1.const_mul q)).add_const k).const_mul n
  have dd (w : ℂ) (hw : w ∈ U) : HasDerivAt d (n * (p - q*w) * f w) w := by
    convert ((((P.second w hw).const_mul p).sub
      ((P.first w hw).const_mul q)).add_const k).const_mul n using 1
    ring
  have tx : ∀ w ∈ U, X (g w) = X w + p * d w := by
    refine eq_from_limit hz hx.2 ?_ ?_
    · simpa only [Function.comp_def, mul_zero, add_zero] using hx.1.add (hdlim.const_mul p)
    intro w hw
    refine ⟨_,(P.first (g w) (hg hw)).comp w (hd w hw).hasDerivAt, ?_⟩
    convert (P.first w hw).add ((dd w hw).const_mul p) using 1
    rw [mul_assoc, hf w hw]
    linear_combination f w * hm w hw
  have ty : ∀ w ∈ U, Y (g w) = Y w + q * d w := by
    refine eq_from_limit hz hy.2 ?_ ?_
    · simpa only [Function.comp_def, mul_zero, add_zero] using hy.1.add (hdlim.const_mul q)
    intro w hw
    refine ⟨_,(P.second (g w) (hg hw)).comp w (hd w hw).hasDerivAt, ?_⟩
    convert (P.second w hw).add ((dd w hw).const_mul q) using 1
    rw [hf w hw]
    ring
  refine Prod.ext (tx z h) (Prod.ext (ty z h) ?_)
  change H (g z) = H z + k * d z
  refine eq_from_limit (v := fun w => H w + k * d w) hz hh.2 ?_ ?_ z h
  · simpa only [Function.comp_def, mul_zero, add_zero] using hh.1.add (hdlim.const_mul k)
  intro w hw
  refine ⟨_,(P.central (g w) (hg hw)).comp w (hd w hw).hasDerivAt, ?_⟩
  convert (P.central w hw).add ((dd w hw).const_mul k) using 1
  rw [mul_assoc, hf w hw, tx w hw, ty w hw]
  dsimp only [d]
  linear_combination -f w * (Y w + q * (n * (p * Y w - q * X w + k))) * hm w hw

/-- Package only local data on one cusp. The coefficient k is in units of width. -/
structure Cusp (f X Y H : ℂ → ℂ) (p q n k : ℂ) where
  g : ℂ → ℂ
  maps : Set.MapsTo g U U
  mobius : ∀ z ∈ U, g z * (1 + q * (n * (p - q*z))) = z + p * (n * (p - q*z))
  jac : ∀ z ∈ U, 1 + q * (n * (p - q*z)) ≠ 0
  weight : ∀ z ∈ U, f (g z) = f z * (1 + q * (n * (p - q*z)))^3
  seq : ℕ → ℂ
  mem : ∀ i, seq i ∈ U
  a : ℂ
  b : ℂ
  c : ℂ
  hx : CommonLimit g seq X a
  hy : CommonLimit g seq Y b
  hh : CommonLimit g seq H c
  coeff : k = q*a-p*b

variable {f X Y H : ℂ → ℂ} {p q n k : ℂ}

theorem Cusp.derivative (C : Cusp f X Y H p q n k) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt C.g (1 / (1 + q * (n * (p - q*z)))^2) z := by
  have he := (((hasDerivAt_id z).const_mul q).const_sub p).const_mul n
  have hd := ((hasDerivAt_id z).add (he.const_mul p)).div
    ((he.const_mul q).const_add 1) (C.jac z hz)
  have h' : C.g =ᶠ[𝓝 z] (fun w => (w+p*(n*(p-q*w)))/(1+q*(n*(p-q*w)))) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact (eq_div_iff (C.jac w hw)).mpr (C.mobius w hw)
  apply HasDerivAt.congr_of_eventuallyEq _ h'
  convert hd using 1
  · rfl
  · simp only [id_eq, Pi.add_apply]
    ring

def values (X Y H : ℂ → ℂ) (z : ℂ) := (X z, Y z, H z)

theorem Cusp.action (C : Cusp f X Y H p q n k) (P : PrimitiveData f X Y H)
    {z : ℂ} (hz : z ∈ U) :
    values X Y H (C.g z) = step p q n k (values X Y H z) := by
  have hw : ∀ w ∈ U, f (C.g w) * deriv C.g w = f w * (1 + q * (n * (p - q*w))) := by
    intro w hw
    rw [C.weight w hw, (C.derivative hw).deriv]
    have hne := C.jac w hw
    field_simp
  have ht := P.continuation C.maps (fun _ hw => (C.derivative hw).differentiableAt)
    C.mobius hw C.mem C.hx C.hy C.hh z hz
  rwa [← C.coeff] at ht

private lemma return_eq {z a b c d e w : ℂ}
    (h₁ : w * (1 + 1 * (1 * (-2 - 1*a))) = a + -2 * (1 * (-2 - 1*a)))
    (h₂ : a * (1 + 2 * (1 * (-1 - 2*b))) = b + -1 * (1 * (-1 - 2*b)))
    (h₃ : b * (1 + 2 * (1 * (1 - 2*c))) = c + 1 * (1 * (1 - 2*c)))
    (h₄ : c * (1 + 2 * (1 * (3 - 2*d))) = d + 3 * (1 * (3 - 2*d)))
    (h₅ : d * (1 + 1 * (1 * (3 - 1*e))) = e + 3 * (1 * (3 - 1*e)))
    (h₆ : e * (1 + 0 * (19 * (1 - 0*z))) = z + 1 * (19 * (1 - 0*z))) : w = z := by
  have t₂ : w*b = -7*b-1 := by
    linear_combination (-1-4*b)*h₁ + (w+3)*h₂
  have t₃ : w*(-c+1) = 11*c-10 := by
    linear_combination (3-4*c)*t₂ - (w+7)*h₃
  have t₄ : w*(d-2) = -15*d+29 := by
    linear_combination (7-4*d)*t₃ + (w+11)*h₄
  have t₅ : w = e-19 := by
    linear_combination (4-e)*t₄ - (w+15)*h₅
  linear_combination t₅ + h₆

/-- Six local weight and limit conditions force global closure on both
primitives. No relation on the translations or on the base is required. -/
theorem fixed_from_six {l u v w s r : ℂ} (P : PrimitiveData f X Y H)
    (C₁ : Cusp f X Y H (-2) 1 1 l) (C₂ : Cusp f X Y H (-1) 2 1 u)
    (C₃ : Cusp f X Y H 1 2 1 v) (C₄ : Cusp f X Y H 3 2 1 w)
    (C₅ : Cusp f X Y H 3 1 1 s) (C₆ : Cusp f X Y H 1 0 19 r)
    {z : ℂ} (hz : z ∈ U) :
    fullCircuit l u v w s r (values X Y H z) = values X Y H z := by
  have h₆ := C₆.maps hz
  have h₅ := C₅.maps h₆
  have h₄ := C₄.maps h₅
  have h₃ := C₃.maps h₄
  have h₂ := C₂.maps h₃
  have h := return_eq (C₁.mobius _ h₂) (C₂.mobius _ h₃) (C₃.mobius _ h₄)
    (C₄.mobius _ h₅) (C₅.mobius _ h₆) (C₆.mobius _ hz)
  rw [fullCircuit, ← C₆.action P hz, ← C₅.action P h₆, ← C₄.action P h₅,
      ← C₃.action P h₄, ← C₂.action P h₃, ← C₁.action P h₂, h]

/-- A single marked family over the upper half-plane. Its parameter is
computed from the normalized primitive. -/
def familyOfPrimitives (P : PrimitiveData f X Y H) {A B : ℂ} (hτ : (-A/B).im ≠ 0)
    (a b : ℂ) : Family U where
  t z := z.val
  τ _ := -A/B
  σ z := -((X z + a) - z.val * (Y z + b))/B
  ct := continuous_subtype_val
  cτ := continuous_const
  cσ := by
    have hx : ContinuousOn X U := fun z hz => (P.first z hz).continuousAt.continuousWithinAt
    have hy : ContinuousOn Y U := fun z hz => (P.second z hz).continuousAt.continuousWithinAt
    have h₁ := continuousOn_iff_continuous_domRestrict.mp hx
    have h₂ := continuousOn_iff_continuous_domRestrict.mp hy
    exact ((h₁.add continuous_const).sub
      (continuous_subtype_val.mul (h₂.add continuous_const))).neg.div_const _
  ht z := ne_of_gt z.property
  hτ _ := hτ

/-- Six signed cusp data and nontriviality modulo constants yield a proper,
marked topological torus family on the universal cover of the regular base. -/
theorem family_from_six {l u v w s r : ℂ} (P : PrimitiveData f X Y H)
    (C₁ : Cusp f X Y H (-2) 1 1 l) (C₂ : Cusp f X Y H (-1) 2 1 u)
    (C₃ : Cusp f X Y H 1 2 1 v) (C₄ : Cusp f X Y H 3 2 1 w)
    (C₅ : Cusp f X Y H 3 1 1 s) (C₆ : Cusp f X Y H 1 0 19 r)
    (hne : ¬ Coboundary l u v w s r) :
    ∃ (A B : ℂ) (F : Family U),
      u-2*l-3*r = A ∧ v-2*l-5*r = 2*A+3*B ∧ w-2*l-7*r = A+7*B ∧ s-l-5*r = 4*B ∧
      B ≠ 0 ∧ (-A/B)^2 + (-A/B) + 5 = 0 ∧ (-A/B).im ≠ 0 ∧
      (∀ z, F.t z = z.val ∧ F.τ z = -A/B ∧
        F.σ z = -((X z + (-l-2*r)) - z.val * (Y z + r))/B) ∧
      IsProperMap (Prod.fst ∘ F.trivialization) := by
  have hI : Complex.I ∈ U := by change 0 < Complex.I.im; simp
  have he := fixed_from_six P C₁ C₂ C₃ C₄ C₅ C₆ hI
  obtain ⟨⟨A,B⟩,⟨h₁,h₂,h₃,h₄,hB,hq,hτ⟩,_⟩ := period_of_fixed he hne
  let F := familyOfPrimitives P (A := A) (B := B) hτ (-l-2*r) r
  exact ⟨A,B,F,h₁,h₂,h₃,h₄,hB,hq,hτ,fun _ => ⟨rfl,rfl,rfl⟩,F.proper_projection⟩

end S3xS3.Analysis

#print axioms S3xS3.Analysis.PrimitiveData.continuation
#print axioms S3xS3.Analysis.fixed_from_six
#print axioms S3xS3.Analysis.family_from_six
