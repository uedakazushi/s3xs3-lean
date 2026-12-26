module
public import CompactModel
public import S3xS3.Lifts
public import Mathlib.Analysis.Complex.Convex

/-! Radial contractions and connected torus loci in the filling charts. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

theorem punctured_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : ℂ) r ∩ {z | z ≠ 0}) := by
  have h : Metric.ball (0 : ℂ) r ∩ {z | z ≠ 0} =
      Complex.exp '' {w : ℂ | w.re < Real.log r} := by
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right,mem_ofPred_eq,mem_image]
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.mpr hz') hz,
        Complex.exp_log hz'⟩
    · rintro ⟨w,hw,rfl⟩
      rw [Complex.norm_exp]
      exact ⟨(Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr),Complex.exp_ne_zero _⟩
  rw [h]
  exact (convex_halfSpace_re_lt _).isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem punctured_plane : IsPreconnected {z : ℂ | z ≠ 0} :=
  by
    rw [show {z : ℂ | z ≠ 0} = Set.range E from Set.ext fun z =>
      ⟨fun hz => ⟨L z, E_L hz⟩, by rintro ⟨w,rfl⟩; exact E_ne w⟩]
    exact isPreconnected_range E_cont

def contract (t : unitInterval) (x : ComplexModel) :=
  triple ((t.val : ℂ)*x 0) ((t.val : ℂ)*x 1) (x 2)

theorem contract_ball {z : ℂ} {r : ℝ} (hz : z ∈ Metric.ball 0 r) (t : unitInterval) :
    (t.val : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball,dist_zero_right] at hz ⊢
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hz

/-- The centres of contraction keep the last coordinate, which may be a unit. -/
structure Radial (s l : Set ComplexModel) : Prop where
  connected : IsPreconnected (s ∩ l)
  invariant : ∀ t, MapsTo (contract t) s s
  anchor : ∃ a b c : ℂ, triple a b c ∈ s ∧ ∀ x ∈ s, triple a b (x 2) ∈ s ∩ l

theorem Radial.extend {s l : Set ComplexModel} (h : Radial s l)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} (hp : IsCoveringMap p) {q : ComplexModel → X} (hq : ContinuousOn q s)
    {f : ComplexModel → Y} (hf : ContinuousOn f (s ∩ l)) (he : ∀ x ∈ s ∩ l, p (f x) = q x) :
    ∃ F : ComplexModel → Y, ContinuousOn F s ∧ (∀ x ∈ s, p (F x) = q x) ∧ EqOn F f (s ∩ l) := by
  obtain ⟨a,b,c,ha,hm⟩ := h.anchor
  refine Lifts.radial hp h.connected hq hf he contract ?_ h.invariant
    (by intros; simp [contract]) (fun x => triple a b (x 2))
    (triple_cont continuous_const continuous_const (ev_cont 2)).continuousOn
    (fun x hx => hm _ hx) (by intros; simp [contract]) ha rfl
  have h₁ : Continuous (fun z : unitInterval × s => (z.1.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hc (i) := (ev_cont i).comp (continuous_subtype_val.comp
    (continuous_snd (X := unitInterval) (Y := s)))
  exact triple_cont (h₁.mul (hc 0)) (h₁.mul (hc 1)) (hc 2)


theorem small_unit {r : ℝ} (hr : 0 < r) : ∃ q : ℂ, q ∈ Metric.ball 0 r ∧ q ≠ 0 := by
  have ht := half_pos hr
  refine ⟨(r/2 : ℝ),?_,Complex.ofReal_ne_zero.mpr ht.ne'⟩
  rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  exact half_lt_self hr

theorem ordinary_radial {r : ℝ} (hr : 0 < r) :
    Radial (tube (Metric.ball 0 r)) {x | x 0 ≠ 0} := by
  constructor
  · let f := fun p : ℂ × ℂ × ℂ => triple p.1 p.2.1 p.2.2
    have hc : Continuous f := triple_cont continuous_fst
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    refine Eq.mp (congrArg IsPreconnected ?_)
      (((punctured_preconnected hr).prod (isPreconnected_univ (α := ℂ × ℂ))).image f hc.continuousOn)
    ext x
    constructor
    · rintro ⟨⟨a,b,c⟩,h,rfl⟩; exact h.1
    · intro h; exact ⟨(x 0,x 1,x 2),⟨h,trivial⟩,triple_e x⟩
  · exact fun t _ hx => contract_ball hx t
  · obtain ⟨a,ha,ha'⟩ := small_unit hr
    exact ⟨a,0,0,ha,fun _ _ => ⟨ha,ha'⟩⟩

def nodeDomain (r : ℝ) (Z : Set ℂ) :=
  (node ⁻¹' Metric.ball 0 r) ∩ {x | x 2 ∈ Z}

theorem node_radial {r : ℝ} (hr : 0 < r) {Z : Set ℂ} (hc : IsPreconnected Z) (hz : 1 ∈ Z) :
    Radial (nodeDomain r Z) {x | node x ≠ 0} := by
  constructor
  · let f := fun p : ℂ × ℂ × ℂ => triple (E p.2.1) (p.1 / E p.2.1) p.2.2
    have he : Continuous (fun p : ℂ × ℂ × ℂ => E p.2.1) :=
      E_cont.comp (continuous_fst.comp continuous_snd)
    have hf : Continuous f := triple_cont he (continuous_fst.div he fun _ => E_ne _)
      (continuous_snd.comp continuous_snd)
    refine Eq.mp (congrArg IsPreconnected ?_)
      (((punctured_preconnected hr).prod ((isPreconnected_univ (α := ℂ)).prod hc)).image
        f hf.continuousOn)
    ext x
    constructor
    · rintro ⟨⟨q,a,z⟩,⟨⟨hq,hn⟩,_,hz'⟩,rfl⟩
      have h : node (f (q,a,z)) = q := mul_div_cancel₀ _ (E_ne _)
      exact ⟨⟨show node (f (q,a,z)) ∈ Metric.ball 0 r by rwa [h],hz'⟩,
        show node (f (q,a,z)) ≠ 0 by rwa [h]⟩
    · rintro ⟨⟨hx,hz'⟩,hn⟩
      refine ⟨(node x,L (x 0),x 2),⟨⟨hx,hn⟩,trivial,hz'⟩,?_⟩
      simp only [f,E_L (node_ne hn).1,node,mul_div_cancel_left₀ _ (node_ne hn).1,triple_e]
  · intro t x hx
    refine ⟨?_,hx.2⟩
    change (t.val : ℂ) * x 0 * ((t.val : ℂ) * x 1) ∈ Metric.ball (0 : ℂ) r
    rw [show (t.val : ℂ) * x 0 * ((t.val : ℂ) * x 1) = t.val * ((t.val : ℂ) * node x) by
      unfold node; ring]
    exact contract_ball (contract_ball hx.1 t) t
  · obtain ⟨b,hb,hb'⟩ := small_unit hr
    have h (c) : node (triple 1 b c) = b := one_mul _
    exact ⟨1,b,1,⟨by change node _ ∈ Metric.ball _ _; rwa [h],hz⟩,fun x hx =>
      ⟨⟨by change node _ ∈ Metric.ball _ _; rwa [h],hx.2⟩,by change node _ ≠ 0; rwa [h]⟩⟩


namespace Six
variable (S : Six)

def radialFilling {e : EndIndex} (F : S.Filling e) : Prop :=
  ∀ i, Radial (F.chart i).P.domain (F.chart i).P.live

theorem end_radial (e : EndIndex) : S.radialFilling (S.fills e) := by
  cases e with
  | none => exact fun _ => ordinary_radial S.exists_ordinary.some.pos
  | some j =>
    cases j using Fin.lastCases with
    | last =>
      simp only [fills,cuspFill,Fin.lastCases_last]
      exact fun _ => node_radial (S.exists_disc 5).some.pos punctured_plane one_ne_zero
    | cast i =>
      simp only [fills,cuspFill,Fin.lastCases_castSucc]
      intro k
      have h := node_radial (S.exists_disc i.castSucc).some.pos
        (isPreconnected_univ (α := ℂ)) (mem_univ 1)
      simp only [nodeDomain,ofPred_true,mem_univ,inter_univ] at h
      exact h

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Radial.extend
#print axioms S3xS3.Analysis.ordinary_radial
#print axioms S3xS3.Analysis.node_radial
#print axioms S3xS3.Analysis.Six.end_radial
