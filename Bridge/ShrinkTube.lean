module
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.IsLocalHomeomorph

/-! Injective variable-radius tubes for local homeomorphisms embedded on the zero section. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Set Filter ContinuousMap
open scoped Topology ContinuousMap

namespace NormalChart
open Metric
variable {X Y E : Type} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [MetricSpace X] (f : Y × E → X)

def base (y : Y) := f (y,0)

/-- The same bound controls distance to the zero section in source and target. -/
def safe : Set (Y × E) :=
  {p | ∃ r : ℝ, ‖p.2‖ < r ∧ dist (f p) (base f p.1) < r ∧
    InjOn f ((base f ⁻¹' ball (base f p.1) (2*r)) ×ˢ ball 0 r)}

omit [TopologicalSpace Y] [NormedSpace ℝ E] in
theorem safe_injective : InjOn f (safe f) := by
  rintro p ⟨r,hr,hf,hi⟩ q ⟨s,hs,hg,hj⟩ he
  have h : dist (base f p.1) (base f q.1) < r + s := by
    apply lt_of_le_of_lt (dist_triangle _ (f p) _)
    exact add_lt_add (by rwa [dist_comm]) (he.symm ▸ hg : dist (f p) _ < s)
  rcases le_total r s with hrs|hsr
  · exact hj ⟨mem_ball.mpr (by linarith),mem_ball_zero_iff.mpr (hr.trans_le hrs)⟩
      ⟨mem_ball_self (by linarith [norm_nonneg p.2]),mem_ball_zero_iff.mpr hs⟩ he
  · exact hi ⟨mem_ball_self (by linarith [norm_nonneg p.2]),mem_ball_zero_iff.mpr hr⟩
      ⟨mem_ball.mpr (by rw [dist_comm]; linarith),mem_ball_zero_iff.mpr (hs.trans_le hsr)⟩ he

omit [NormedSpace ℝ E] in
theorem safe_nhds (h : Topology.IsEmbedding (base f)) {D : Set (Y × E)}
    (hf : IsLocalHomeomorphOn f D) (y : Y) (hy : (y,0) ∈ D) :
    safe f ∈ 𝓝 (y,0) := by
  obtain ⟨e,he,hfe⟩ := hf (y,0) hy
  have hi : InjOn f e.source := hfe ▸ e.injOn
  obtain ⟨V,hV,W,hW,hd⟩ := mem_nhds_prod_iff.mp (e.open_source.mem_nhds he)
  rw [h.toIsInducing.nhds_eq_comap,mem_comap] at hV
  obtain ⟨T,hT,hv⟩ := hV
  obtain ⟨s,hs,ht⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨d,hd',hw⟩ := Metric.mem_nhds_iff.mp hW
  let r := min (s/3) d
  have hr : 0 < r := lt_min (by positivity) hd'
  have hr' : 3*r ≤ s := by have := min_le_left (s/3) d; unfold r; linarith
  have h₁ := hf.continuousAt hy
  have h₂ := (h.continuous.comp continuous_fst).continuousAt (x := (y,(0:E)))
  have h₃ : ∀ᶠ p in 𝓝 (y,(0:E)), dist (f p) (base f p.1) < r :=
    (h₁.dist h₂).eventually_lt continuousAt_const (by
      change dist (f (y,0)) (f (y,0)) < r
      rwa [dist_self])
  filter_upwards [h₃,h₂ (ball_mem_nhds _ hr),continuous_snd.continuousAt
    (ball_mem_nhds (0:E) hr)] with p hp hb hz
  refine ⟨r,mem_ball_zero_iff.mp hz,hp,hi.mono (Subset.trans ?_ hd)⟩
  apply Set.prod_mono
  · apply Subset.trans _ hv
    exact preimage_mono ((ball_subset_ball' (by
      have hb' : dist (base f p.1) (base f y) < r := hb
      linarith)).trans ht)
  · exact (ball_subset_ball (min_le_right _ _)).trans hw

end

variable [NormalSpace Y] [ParacompactSpace Y]

omit [NormedSpace ℝ E] in
theorem radius {D : Set (Y × E)} (h : ∀ y, D ∈ 𝓝 (y,(0:E))) :
    ∃ r : C(Y,ℝ), (∀ y, 0 < r y) ∧ ∀ y z, ‖z‖ < r y → (y,z) ∈ D := by
  let t (y : Y) := {r : ℝ | 0 < r ∧ ∀ z, ‖z‖ < r → (y,z) ∈ D}
  have ht (y) : Convex ℝ (t y) := by
    apply OrdConnected.convex
    exact ⟨fun _ ha _ hb _ hc ↦ ⟨ha.1.trans_le hc.1,fun z hz ↦ hb.2 z (hz.trans_le hc.2)⟩⟩
  have hl (y : Y) : ∃ r, ∀ᶠ w in 𝓝 y, r ∈ t w := by
    obtain ⟨V,hV,W,hW,hs⟩ := mem_nhds_prod_iff.mp (h y)
    obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp hW
    exact ⟨r,Filter.mem_of_superset hV fun w hw' ↦
      ⟨hr,fun z hz ↦ hs (show (w,z) ∈ _ ×ˢ _ from ⟨hw',hw (mem_ball_zero_iff.mpr hz)⟩)⟩⟩
  obtain ⟨r,hr⟩ := exists_continuous_forall_mem_convex_of_local_const ht hl
  exact ⟨r,fun y ↦ (hr y).1,fun y ↦ (hr y).2⟩


omit [NormalSpace Y] [ParacompactSpace Y] in
def scale (r : C(Y,ℝ)) (hr : ∀ y, 0 < r y) : Y × E ≃ₜ Y × E where
  toFun p := (p.1,r p.1 • p.2)
  invFun p := (p.1,(r p.1)⁻¹ • p.2)
  left_inv _ := Prod.ext rfl (inv_smul_smul₀ (hr _).ne' _)
  right_inv _ := Prod.ext rfl (smul_inv_smul₀ (hr _).ne' _)
  continuous_toFun := continuous_fst.prodMk ((r.continuous.comp continuous_fst).smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (((r.continuous.inv₀ fun y ↦ (hr y).ne').comp continuous_fst).smul continuous_snd)

omit [NormalSpace Y] [ParacompactSpace Y] in
theorem compressed (r : C(Y,ℝ)) (hr : ∀ y, 0 < r y) :
    ∃ j : Y × E → Y × E, Topology.IsOpenEmbedding j ∧ (∀ y, j (y,0) = (y,0)) ∧
      ∀ p, ‖(j p).2‖ < r (j p).1 := by
  let e := (Homeomorph.refl Y).prodCongr (Homeomorph.unitBall (E := E))
  let v := Prod.map (id : Y → Y) (Subtype.val : ball (0:E) 1 → E)
  have hv : Topology.IsOpenEmbedding v :=
    (Homeomorph.refl Y).isOpenEmbedding.prodMap isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨scale r hr ∘ v ∘ e,(scale r hr).isOpenEmbedding.comp (hv.comp e.isOpenEmbedding),?_,?_⟩
  · intro y
    change (y,r y • ((Homeomorph.unitBall (0:E)).val)) = _
    rw [Homeomorph.coe_unitBall_apply_zero,smul_zero]
  · intro p
    change ‖r p.1 • (Homeomorph.unitBall p.2).val‖ < r p.1
    rw [norm_smul,Real.norm_of_nonneg (hr _).le]
    exact mul_lt_of_lt_one_right (hr _) (mem_ball_zero_iff.mp (Homeomorph.unitBall p.2).property)

theorem shrink [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {f : Y × E → X} {D : Set (Y × E)} (ho : IsOpen D) (h₀ : ∀ y, (y,0) ∈ D)
    (hf : IsLocalHomeomorphOn f D) (he : Topology.IsEmbedding (base f)) :
    ∃ j : Y × E → Y × E, Topology.IsOpenEmbedding (f ∘ j) ∧ Function.Injective j ∧
      (∀ y, j (y,0) = (y,0)) ∧ ∀ p, j p ∈ D := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨r,hr,hm⟩ := radius (D := D ∩ safe f)
    (fun y ↦ inter_mem (ho.mem_nhds (h₀ y)) (safe_nhds f he hf y (h₀ y)))
  obtain ⟨j,hj,hz,hb⟩ := compressed (E := E) r hr
  have hh (p) : j p ∈ D ∩ safe f := hm _ _ (hb p)
  have hl : IsLocalHomeomorph (f ∘ j) := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hf.comp hj.isLocalHomeomorph.isLocalHomeomorphOn (fun p _ ↦ (hh p).1))
  refine ⟨j,hl.isOpenEmbedding_of_injective ?_,hj.injective,hz,fun p ↦ (hh p).1⟩
  exact fun {p q} e ↦ hj.injective (safe_injective f (hh p).2 (hh q).2 e)

end NormalChart

end S3xS3.Analysis
#print axioms S3xS3.Analysis.NormalChart.safe_injective
#print axioms S3xS3.Analysis.NormalChart.safe_nhds
#print axioms S3xS3.Analysis.NormalChart.radius
#print axioms S3xS3.Analysis.NormalChart.shrink
