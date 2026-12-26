module
public import PrimitiveFace
public import BeltCoordinates
public import Wikipedia.SmoothSixDPoincare.FramedSurgeryBeltComplement

/-! Glue the standard complement map to the original core in straightened tube coordinates. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology

namespace Surgery
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Vector 6) M]
  [T2Space M]

open FramedSurgery Stereo
abbrev beltDomain := NewPatch (Vector 4) (Vector 3)

structure Aligned (A : Face M) where
  data : SmoothBoundaryData (E := Vector 4) A 2
  L : Split
  D : let _ := data.charted; Result A ≃ₘ⟮𝓡 6, 𝓡 6⟯ Sphere 6
  r : ℝ
  pos : 0 < r
  agrees : let _ := data.charted
           ∀ z : beltDomain, ‖z.1.val‖ < r →
             D (newMap (E := Vector 4) A 2 z) = L.tube (z.1.val,z.2)

abbrev old (A : Face M) := oldPatch (E := Vector 4) A
abbrev onBelt (A : Face M) := beltMap (E := Vector 4) A 2
abbrev oldIncl (A : Face M) := oldMap (E := Vector 4) A 2

variable {A : Face M}

omit [T2Space M] in
theorem face_source (s : Sphere 3) {v : Vector 3} (hv : ‖v‖ ≤ 1) :
    (s,v) ∈ A.chart.source :=
  A.source ⟨mem_univ _,mem_closedBall_zero_iff.mpr hv⟩

omit [T2Space M] in
theorem chart_zero (A : Face M) (s : Sphere 3) : A.chart (s,0) = core A s :=
  A.point s ⟨0,by simp⟩

omit [T2Space M] in
theorem chart_symm_core (A : Face M) (s : Sphere 3) : A.chart.symm (core A s) = (s,0) := by
  rw [← chart_zero]
  exact A.chart.left_inv (face_source s (by simp))

namespace Aligned
variable (a : Aligned A)

def send (x : old A) : Sphere 6 := a.D (oldIncl A x)

def recover (p : Sphere 6) : old A :=
  let _ := a.data.charted
  a.data.oldPartial.symm (a.D.symm p)

theorem on_belt (t : Sphere 2) : a.D (onBelt A t) = a.L.belt t :=
  a.agrees (⟨0, by simp [openUnitDisk]⟩, t) (by simpa using a.pos)

theorem outside_iff (x : Result A) :
    a.D x ∈ a.L.outside ↔ x ∈ a.data.oldPartial.target := by
  rw [a.L.outside_eq,a.data.oldPartial_target]
  change a.D x ∉ range a.L.belt ↔ x ∉ range (onBelt A)
  have he : a.L.belt = a.D ∘ onBelt A := funext (fun t ↦ (a.on_belt t).symm)
  let _ := a.data.charted
  rw [he]
  exact not_congr (exists_congr fun _ ↦ a.D.injective.eq_iff)

theorem send_mem (x : old A) : a.send x ∈ a.L.outside := by
  apply (a.outside_iff _).mpr
  rw [a.data.oldPartial_target]
  exact (oldBeltMap (E := Vector 4) A 2 x).property

theorem recover_send (x : old A) : a.recover (a.send x) = x := by
  let _ := a.data.charted
  unfold recover send oldIncl
  rw [a.D.symm_apply_apply,← a.data.old_point x]
  exact a.data.oldPartial.left_inv (by rw [a.data.old_source]; trivial)

theorem send_recover {p : Sphere 6} (hp : p ∈ a.L.outside) : a.send (a.recover p) = p := by
  let _ := a.data.charted
  have h := (a.outside_iff (a.D.symm p)).mp (by rwa [a.D.apply_symm_apply])
  unfold recover send oldIncl
  rw [← a.data.old_point]
  exact (congrArg a.D (a.data.oldPartial.right_inv h)).trans (a.D.apply_symm_apply _)

theorem send_smooth : ContMDiff (𝓡 6) (𝓡 6) ∞ a.send := by
  let _ := a.data.charted
  have h := a.data.oldPartial.contMDiffOn
  rw [a.data.old_source,contMDiffOn_univ] at h
  exact a.D.contMDiff.comp (h.congr (fun x ↦ (a.data.old_point x).symm))

theorem recover_smooth {p : Sphere 6} (hp : p ∈ a.L.outside) :
    ContMDiffAt (𝓡 6) (𝓡 6) ∞ a.recover p := by
  let _ := a.data.charted
  have h := (a.outside_iff (a.D.symm p)).mp (by rwa [a.D.apply_symm_apply])
  exact (a.data.oldPartial.contMDiffOn_invFun.contMDiffAt
    (a.data.oldPartial.open_target.mem_nhds h)).comp p (a.D.symm.contMDiff p)

def forward (x : M) : SphereProduct := by
  classical
  exact if h : x ∈ old A then a.L.toProduct (a.send ⟨x,h⟩)
    else ((A.chart.symm x).1,pole)

def back (q : SphereProduct) : M := by
  classical
  exact if q.2 = pole then core A q.1 else (a.recover (a.L.fromProduct q)).val

@[simp] theorem forward_core (s : Sphere 3) : a.forward (core A s) = (s,pole) := by
  have h : core A s ∉ old A := fun hc ↦ hc ⟨s,rfl⟩
  rw [forward,dite_eq_right h]
  exact congrArg (fun y : Sphere 3 × Vector 3 ↦ (y.1,pole)) (chart_symm_core A s)

@[simp] theorem forward_old (x : old A) : a.forward x.val = a.L.toProduct (a.send x) := by
  rw [forward,dite_eq_left x.property]

theorem back_forward (x : M) : a.back (a.forward x) = x := by
  by_cases hx : x ∈ range (core A)
  · obtain ⟨s,rfl⟩ := hx
    simp [back]
  let y : old A := ⟨x,hx⟩
  change a.back (a.forward y.val) = y.val
  rw [forward_old,back,ite_eq_right (a.L.toProduct_ne _),a.L.from_to (a.send_mem y),recover_send]

theorem forward_back (q : SphereProduct) : a.forward (a.back q) = q := by
  by_cases hq : q.2 = pole
  · rw [back,ite_eq_left hq,forward_core,← hq]
  rw [back,ite_eq_right hq,forward_old,send_recover _ (a.L.fromProduct_mem _),a.L.to_from hq]

theorem forward_chart (s : Sphere 3) {v : Vector 3} (hv : ‖v‖ < 1) (hr : ‖v‖ < a.r) :
    a.forward (A.chart (s,v)) = (s,innerChart v) := by
  by_cases h : v = 0
  · rw [h,chart_zero,forward_core,inner_zero]
  let z : Overlap (Vector 4) (Vector 3) := (s,⟨v,h,hv⟩)
  have h₁ : A.chart (s,v) = (oldOverlap A z).val :=
    A.point s ⟨v,mem_closedBall_zero_iff.mpr hv.le⟩
  let w := newOverlap 3 2 z
  have hw : ‖w.1.val‖ < a.r := by
    change ‖‖v‖ • s.val‖ < a.r
    rwa [norm_smul,Real.norm_of_nonneg (norm_nonneg v),norm_eq_of_mem_sphere s,mul_one]
  have h₂ : (w.1.val,w.2) = (‖v‖ • s.val,ray v) :=
    Prod.ext rfl (Subtype.ext (ray_val h).symm)
  have h₃ : a.send (oldOverlap A z) = a.L.tube (‖v‖ • s.val,ray v) := by
    exact (congrArg a.D (overlap_identification A 2 z)).trans
      ((a.agrees w hw).trans (congrArg a.L.tube h₂))
  rw [h₁,forward_old,h₃,a.L.filling s h]

theorem forward_on_old : ContMDiffOn (𝓡 6) S3xS3.P ∞ a.forward (old A) := by
  apply (contMDiffOn_iff_openSubset (old A) _).mpr
  have he : (fun x : old A ↦ a.forward x.val) = a.L.toProduct ∘ a.send := funext a.forward_old
  rw [he]
  exact fun x ↦ (a.L.toProduct_smooth (a.send_mem x)).comp x (a.send_smooth x)

theorem back_smooth_of_ne {q : SphereProduct} (hq : q.2 ≠ pole) :
    ContMDiffAt S3xS3.P (𝓡 6) ∞ a.back q := by
  have h : ContMDiffAt S3xS3.P (𝓡 6) ∞
      (fun z ↦ (a.recover (a.L.fromProduct z)).val) q :=
    contMDiff_subtype_val.contMDiffAt.comp q
      ((a.recover_smooth (a.L.fromProduct_mem q)).comp q (a.L.fromProduct_smooth hq))
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq] with z hz
  exact ite_eq_right hz

theorem forward_smooth : ContMDiff (𝓡 6) S3xS3.P ∞ a.forward := by
  intro x
  by_cases hx : x ∈ range (core A)
  · obtain ⟨s,rfl⟩ := hx
    have h₀ : core A s ∈ A.chart.target := by
      rw [← chart_zero]
      exact A.chart.map_source (face_source s (by simp))
    have h : ContMDiffAt (𝓡 6) S3xS3.P ∞ A.chart.symm (core A s) :=
      A.chart.contMDiffOn_invFun.contMDiffAt (A.chart.open_target.mem_nhds h₀)
    have hc : ContMDiffAt (𝓡 6) S3xS3.P ∞
        (fun z ↦ ((A.chart.symm z).1,innerChart (A.chart.symm z).2)) (core A s) :=
      h.fst.prodMk (inner_smooth.contMDiffAt.comp _ h.snd)
    apply hc.congr_of_eventuallyEq
    have hm : ‖(A.chart.symm (core A s)).2‖ < min 1 a.r := by
      rw [chart_symm_core]
      simpa using lt_min zero_lt_one a.pos
    filter_upwards [A.chart.open_target.mem_nhds h₀,
      h.snd.continuousAt.norm.eventually (gt_mem_nhds hm)] with z hz hv
    exact (congrArg a.forward (A.chart.right_inv hz)).symm.trans
      (a.forward_chart _ (lt_min_iff.mp hv).1 (lt_min_iff.mp hv).2)
  exact a.forward_on_old.contMDiffAt ((old A).isOpen.mem_nhds hx)

theorem back_smooth : ContMDiff S3xS3.P (𝓡 6) ∞ a.back := by
  intro q
  by_cases hq : q.2 = pole
  · have hn : -q.2 ≠ pole := by
      have h : -q.2 = outer 0 := by rw [hq,← inner_zero,innerChart,neg_zero,neg_neg]
      exact h ▸ outer_ne 0
    have h : ContMDiffAt S3xS3.P S3xS3.P ∞
        (fun z : SphereProduct ↦ (z.1,projectInner z.2)) q :=
      contMDiffAt_fst.prodMk ((project_inner_smooth hn).comp q contMDiffAt_snd)
    have hm : ‖projectInner q.2‖ < min 1 a.r := by
      rw [hq,← inner_zero,project_inner,norm_zero]
      exact lt_min zero_lt_one a.pos
    have hc : ContMDiffAt S3xS3.P (𝓡 6) ∞
        (fun z : SphereProduct ↦ A.chart (z.1,projectInner z.2)) q :=
      (A.chart.contMDiffOn.contMDiffAt (A.chart.open_source.mem_nhds
        (face_source q.1 (lt_min_iff.mp hm).1.le))).comp q h
    apply hc.congr_of_eventuallyEq
    have hu : ∀ᶠ z : SphereProduct in 𝓝 q, -z.2 ≠ pole :=
      (isOpen_ne_fun ((contMDiff_neg_sphere (m := ∞) (n := 3)).continuous.comp continuous_snd) continuous_const).mem_nhds hn
    filter_upwards [hu,h.snd.continuousAt.norm.eventually (gt_mem_nhds hm)] with z hz hv
    apply (LeftInverse.injective a.back_forward)
    rw [a.forward_back,a.forward_chart _ (lt_min_iff.mp hv).1 (lt_min_iff.mp hv).2,
      inner_project hz]
  exact a.back_smooth_of_ne hq

def product : M ≃ₘ⟮𝓡 6, S3xS3.P⟯ SphereProduct where
  toFun := a.forward
  invFun := a.back
  left_inv := a.back_forward
  right_inv := a.forward_back
  contMDiff_toFun := a.forward_smooth
  contMDiff_invFun := a.back_smooth

end Aligned

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.Aligned.outside_iff
#print axioms S3xS3.Analysis.Surgery.Aligned.back_forward
#print axioms S3xS3.Analysis.Surgery.Aligned.forward_back
#print axioms S3xS3.Analysis.Surgery.Aligned.forward_chart
#print axioms S3xS3.Analysis.Surgery.Aligned.forward_smooth
#print axioms S3xS3.Analysis.Surgery.Aligned.back_smooth
#print axioms S3xS3.Analysis.Surgery.Aligned.product
