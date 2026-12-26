module
public import FourierRoot

/-! Primitives in a cusp frame. Integrate in the nome first; the only
logarithmic term is the explicit linear factor in the frame coordinate. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Metric

theorem primitive_germ {v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 0 ∧ ∀ᶠ z in 𝓝 0, HasDerivAt B (v z) z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hv.eventually_analyticAt
  have h : DifferentiableOn ℂ v (ball 0 r) :=
    fun _ hw => (hs hw : AnalyticAt ℂ v _).differentiableAt.differentiableWithinAt
  obtain ⟨B,h0,hB⟩ := h.isExactOn_ball.with_val_at 0 0
  have h' : DifferentiableOn ℂ B (ball 0 r) :=
    fun w hw => (hB w hw).differentiableAt.differentiableWithinAt
  exact ⟨B,h'.analyticOnNhd isOpen_ball _ (mem_ball_self hr),h0,
    by filter_upwards [ball_mem_nhds (0:ℂ) hr] using hB⟩

theorem high_difference {F G : ℂ → ℂ} (h : ∀ᶠ z in high, ∃ r,
    HasDerivAt F r z ∧ HasDerivAt G r z) :
    ∃ c : ℂ, ∀ᶠ z in high, F z = c + G z := by
  obtain ⟨b,hb⟩ := high_iff.mp h
  have hd (w : ℂ) (hw : b < w.im) : HasDerivAt (F-G) 0 w := by
    obtain ⟨r,h1,h2⟩ := hb w hw
    simpa only [sub_self] using h1.sub h2
  obtain ⟨z,hz⟩ := (high_gt b).exists
  refine ⟨F z - G z,?_⟩
  filter_upwards [high_gt b] with w hw
  apply sub_eq_iff_eq_add.mp
  exact (isOpen_lt continuous_const Complex.continuous_im).is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt b).isPreconnected
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun {v} hv => (hd v hv).deriv) hw hz

variable {n : ℕ} {g : ModularMatrix} {f X Y H : ℂ → ℂ}

/-- Local primitive data in the moving frame. -/
structure Integrals (f : ℂ → ℂ) (g : ModularMatrix) (n : ℕ) where
  B : ℂ → ℂ
  C : ℂ → ℂ
  D : ℂ → ℂ
  holB : AnalyticAt ℂ B 0
  holC : AnalyticAt ℂ C 0
  holD : AnalyticAt ℂ D 0
  zeroB : B 0 = 0
  zeroC : C 0 = 0
  zeroD : D 0 = 0
  simpleB : deriv B 0 ≠ 0
  dB : ∀ᶠ z in high, HasDerivAt (B ∘ nome n) (slash f g z) z
  dC : ∀ᶠ z in high, HasDerivAt (C ∘ nome n) (-B (nome n z)) z
  dD : ∀ᶠ z in high, HasDerivAt (D ∘ nome n) (C (nome n z) * slash f g z) z

theorem Expansion.integrate (e : Expansion f g n) (hn : 0 < n) :
    Nonempty (Integrals f g n) := by
  obtain ⟨v,hv,h0,he⟩ := e
  have hr := rate_ne hn
  obtain ⟨B,hB,hB0,dB⟩ := primitive_germ
    (show AnalyticAt ℂ (fun t => v t / rate n) 0 from hv.div analyticAt_const hr)
  have hd : deriv B 0 ≠ 0 := by rw [dB.self_of_nhds.deriv]; exact div_ne_zero h0 hr
  obtain ⟨u,hu,_,heu⟩ := simple_factor hB hB0 hd
  obtain ⟨C,hC,hC0,dC⟩ := primitive_germ
    (show AnalyticAt ℂ (fun t => -u t / rate n) 0 from hu.neg.div analyticAt_const hr)
  obtain ⟨D,hD,hD0,dD⟩ := primitive_germ
    (show AnalyticAt ℂ (fun t => C t * v t / rate n) 0 from (hC.mul hv).div analyticAt_const hr)
  refine ⟨B,C,D,hB,hC,hD,hB0,hC0,hD0,hd,?_,?_,?_⟩
  · filter_upwards [he,(nome_zero hn).eventually dB] with z hz hz'
    convert hz'.comp z (nome_deriv n z) using 1
    rw [hz]
    field_simp
  · filter_upwards [(nome_zero hn).eventually dC,(nome_zero hn).eventually heu] with z hz hz'
    convert hz.comp z (nome_deriv n z) using 1
    rw [hz']
    field_simp
  · filter_upwards [he,(nome_zero hn).eventually dD] with z hz hz'
    convert hz'.comp z (nome_deriv n z) using 1
    rw [hz]
    field_simp


theorem PrimitiveData.frame_deriv (P : PrimitiveData f X Y H) (g : ModularMatrix)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (X ∘ mob g) (topRow g z * slash f g z) z ∧
    HasDerivAt (Y ∘ mob g) (botRow g z * slash f g z) z ∧
    HasDerivAt (H ∘ mob g)
      ((X (mob g z) * botRow g z - Y (mob g z) * topRow g z) * slash f g z) z := by
  have hd := mob_deriv g hz
  have h := mob_maps g z
  have hn := botRow_ne g hz
  refine ⟨?_,?_,?_⟩
  · convert (P.first _ h).comp z hd using 1
    rw [slash,← mob_times g hz]
    field_simp
  · convert (P.second _ h).comp z hd using 1
    rw [slash]
    field_simp
  · convert (P.central _ h).comp z hd using 1
    rw [slash,← mob_times g hz]
    field_simp

def rowPrimitive (L : Integrals f g n) (p r z : ℂ) : ℂ :=
  (p*z + r) * L.B (nome n z) + p * L.C (nome n z)

theorem Integrals.row (L : Integrals f g n) (p r : ℂ) :
    ∀ᶠ z in high, HasDerivAt (rowPrimitive L p r) ((p*z+r) * slash f g z) z := by
  filter_upwards [L.dB,L.dC] with z hb hc
  convert ((((hasDerivAt_id' z).const_mul p).add_const r).mul hb).add (hc.const_mul p) using 1
  · rfl
  simp only [Function.comp_apply]
  ring

/-- All three constants of integration in a single cusp frame. -/
structure Constants (X Y H : ℂ → ℂ) (L : Integrals f g n) where
  x : ℂ
  y : ℂ
  h : ℂ
  first : ∀ᶠ z in high, X (mob g z) = x + rowPrimitive L (g.val 0 0) (g.val 0 1) z
  second : ∀ᶠ z in high, Y (mob g z) = y + rowPrimitive L (g.val 1 0) (g.val 1 1) z
  third : ∀ᶠ z in high, H (mob g z) = h +
    (x * (Y (mob g z) - y) - y * (X (mob g z) - x) + L.D (nome n z))

theorem row_projection (L : Integrals f g n) (z x y : ℂ) :
    (x + rowPrimitive L (g.val 0 0) (g.val 0 1) z) * botRow g z -
      (y + rowPrimitive L (g.val 1 0) (g.val 1 1) z) * topRow g z =
    x * botRow g z - y * topRow g z + L.C (nome n z) := by
  unfold rowPrimitive botRow topRow
  linear_combination L.C (nome n z) * complex_det g

theorem Integrals.constants (L : Integrals f g n) (P : PrimitiveData f X Y H) :
    Nonempty (Constants X Y H L) := by
  obtain ⟨x,hx⟩ := high_difference (F := X ∘ mob g)
    (G := rowPrimitive L (g.val 0 0) (g.val 0 1)) (by
      filter_upwards [high_mem,L.row (g.val 0 0) (g.val 0 1)] with z hz h
      exact ⟨_,(P.frame_deriv g hz).1,h⟩)
  obtain ⟨y,hy⟩ := high_difference (F := Y ∘ mob g)
    (G := rowPrimitive L (g.val 1 0) (g.val 1 1)) (by
      filter_upwards [high_mem,L.row (g.val 1 0) (g.val 1 1)] with z hz h
      exact ⟨_,(P.frame_deriv g hz).2.1,h⟩)
  let K := fun z => x * (Y (mob g z) - y) - y * (X (mob g z) - x) + L.D (nome n z)
  obtain ⟨h,hh⟩ := high_difference (F := H ∘ mob g) (G := K) (by
    filter_upwards [high_mem,L.dD,hx,hy] with z hz hd hx' hy'
    obtain ⟨dx,dy,dh⟩ := P.frame_deriv g hz
    refine ⟨_,dh,?_⟩
    convert (((dy.sub_const y).const_mul x).sub ((dx.sub_const x).const_mul y)).add hd using 1
    · rfl
    simp only [Function.comp_apply] at hx' hy'
    rw [hx',hy',row_projection]
    ring)
  exact ⟨x,y,h,hx,hy,hh⟩

theorem Constants.projection {L : Integrals f g n} (K : Constants X Y H L) (a b : ℂ) :
    ∀ᶠ z in high,
      (X (mob g z) + a - mob g z * (Y (mob g z) + b)) * botRow g z =
        (K.x + a) * botRow g z - (K.y + b) * topRow g z + L.C (nome n z) := by
  filter_upwards [high_mem,K.first,K.second] with z hz hx hy
  rw [hx,hy,← row_projection L z (K.x+a) (K.y+b),← mob_times g hz]
  ring

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Expansion.integrate
#print axioms S3xS3.Analysis.Integrals.constants
#print axioms S3xS3.Analysis.Constants.projection
