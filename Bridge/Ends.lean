module
public import WideReduction

/-! Identifying the centres and gluing different ends through their live charts. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

theorem Marking.index_injective (M : Marking) : Function.Injective M.index := by
  intro i j h
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [Marking.index,Fin.lastCases_last,Fin.lastCases_castSucc] at h
  · rfl
  · exact False.elim ((Fin.succ_ne_zero _) h.symm)
  · exact False.elim ((Fin.succ_ne_zero _) h)
  · exact congrArg Fin.castSucc (M.labels.injective (Fin.succ_injective _ h))

theorem Marking.index_surjective (M : Marking) : Function.Surjective M.index :=
  Finite.surjective_of_injective M.index_injective

abbrev EndIndex := Option (Fin 6)

namespace Six
variable (S : Six)

/-- The exceptional regular value is at x=0. At each of the six cusps
the reciprocal T=1/x is the finite coordinate. -/
def centre : EndIndex → ℂ
  | none => 0
  | some j => Sheet.omitted (S.M.index j)

def readBase : EndIndex → S.Regular → ℂ
  | none => S.baseX
  | some _ => S.baseT

theorem avoids_cusp (j : Fin 6) {x : S.Regular} (hx : S.baseX x ≠ 0) :
    S.baseT x ≠ S.centre (some j) := by
  change (S.baseX x)⁻¹ ≠ Sheet.omitted (S.M.index j)
  cases S.M.index j using Fin.cases with
  | zero => exact inv_ne_zero hx
  | succ i =>
    intro he
    have hh : S.baseX x = (Sheet.poles i).val := inv_injective he
    have hz : Belyi.D.eval (S.baseX x) ≠ 0 := (S.regularBase x).property
    rw [hh] at hz
    exact hz (Sheet.poles i).property

theorem avoids (e : EndIndex) {x : S.Regular} (hx : S.baseX x ≠ 0) :
    S.readBase e x ≠ S.centre e := by
  cases e
  · exact hx
  · exact S.avoids_cusp _ hx

theorem readBase_cont (e : EndIndex) {x} (hx : S.baseX x ≠ 0) :
    ContinuousAt (S.readBase e) x := by
  cases e
  · exact S.baseX_continuous.continuousAt
  · exact S.baseX_continuous.continuousAt.inv₀ hx

theorem centre_disjoint {e d : EndIndex} (hne : e ≠ d) :
    ¬(if e.isSome = d.isSome then S.centre e = S.centre d else S.centre e * S.centre d = 1) := by
  cases e <;> cases d <;> simp [centre] at hne ⊢
  exact fun h => hne (S.M.index_injective (Sheet.distinct h))

/-- An end chart, including the continuous extension to the appropriate
coordinate line of the base. -/
structure Located (e : EndIndex) where
  P : Patch S.Regular
  base : ComplexModel → ℂ
  continuousAt : ∀ x ∈ P.domain, ContinuousAt base x
  fits : ∀ x ∈ P.domain, x ∈ P.live → S.Fits P.param P.coeff x
  nonzero : ∀ x ∈ P.domain, x ∈ P.live → S.baseX (P.param x) ≠ 0
  onLive : ∀ x ∈ P.domain, x ∈ P.live → S.readBase e (P.param x) = base x
  boundary : ∀ x ∈ P.domain, x ∉ P.live → base x = S.centre e

namespace Located
variable {S} {e d : EndIndex} (C : S.Located e) (D : S.Located d)

theorem local_map {x} (hx : x ∈ C.P.domain) (hl : x ∈ C.P.live) :
    IsLocalHomeomorphOn C.P.param {x} :=
  (C.fits _ hx hl).local_map (C.P.unit _ hx)

theorem regular_overlap : C.P.RegularOverlap D.P := by
  intro x hx y hy h
  exact ⟨(C.fits _ hx h.1).change (D.fits _ hy h.2.1) (D.P.unit _ hy) h.2.2,
    D.local_map hy h.2.1⟩

theorem live_left {x y} (hx : x ∈ C.P.domain) (hy : y ∈ D.P.domain)
    (h : C.P.Meets D.P x y) (hl : y ∈ D.P.live) : x ∈ C.P.live := by
  have ht := (S.readBase_cont e (D.nonzero _ hy hl)).comp ((D.local_map hy hl).continuousAt rfl)
  have he : C.base x = S.readBase e (D.P.param y) := by
    refine tendsto_nhds_unique_of_frequently_eq
      ((C.continuousAt _ hx).tendsto.comp (continuous_fst.tendsto (x,y)))
      (ht.tendsto.comp (continuous_snd.tendsto (x,y))) (h.mp ?_)
    filter_upwards [(C.P.isOpen.prod D.P.isOpen).eventually_mem
      (show (x,y) ∈ _ ×ˢ _ from ⟨hx,hy⟩)] with p hp ho
    exact (C.onLive _ hp.1 ho.1).symm.trans (congrArg _ ho.2.2)
  by_contra hn
  exact S.avoids e (D.nonzero _ hy hl) (he.symm.trans (C.boundary _ hx hn))

theorem match_base {x y} (hx : x ∈ C.P.domain) (hy : y ∈ D.P.domain)
    (h : C.P.Meets D.P x y) :
    if e.isSome = d.isSome then C.base x = D.base y else C.base x * D.base y = 1 := by
  have ht := (C.continuousAt _ hx).tendsto.comp (continuous_fst.tendsto (x,y))
  have hu := (D.continuousAt _ hy).tendsto.comp (continuous_snd.tendsto (x,y))
  have ho := (C.P.isOpen.prod D.P.isOpen).eventually_mem
    (show (x,y) ∈ _ ×ˢ _ from ⟨hx,hy⟩)
  split
  next he =>
    refine tendsto_nhds_unique_of_frequently_eq ht hu (h.mp ?_)
    filter_upwards [ho] with p hp h'
    change C.base p.1 = D.base p.2
    rw [← C.onLive _ hp.1 h'.1,← D.onLive _ hp.2 h'.2.1,h'.2.2]
    cases e <;> cases d <;> first | rfl | contradiction
  next he =>
    refine tendsto_nhds_unique_of_frequently_eq (ht.mul hu) tendsto_const_nhds (h.mp ?_)
    filter_upwards [ho] with p hp h'
    change C.base p.1 * D.base p.2 = 1
    rw [← C.onLive _ hp.1 h'.1,← D.onLive _ hp.2 h'.2.1,h'.2.2]
    have hn := D.nonzero _ hp.2 h'.2.1
    cases e <;> cases d <;> first | contradiction | exact mul_inv_cancel₀ hn | exact inv_mul_cancel₀ hn

theorem live_transition {x y} (hx : x ∈ C.P.domain) (hy : y ∈ D.P.domain)
    (h : C.P.Meets D.P x y) (hl : x ∈ C.P.live) : C.P.Transition D.P x y := by
  have hr := D.live_left C hy hx h.symm hl
  exact Patch.transition_of_live (C.regular_overlap D) hx hy h hl hr
    ((C.local_map hx hl).continuousAt rfl) ((D.local_map hy hr).continuousAt rfl)

theorem compatible (hne : e ≠ d) : C.P.Compatible D.P := by
  intro x hx y hy h
  apply C.live_transition D hx hy h
  by_contra hl
  have hr := mt (C.live_left D hx hy h) hl
  have hi := C.match_base D hx hy h
  rw [C.boundary _ hx hl,D.boundary _ hy hr] at hi
  exact S.centre_disjoint hne hi

end Located

structure Filling (e : EndIndex) where
  I : Type
  finite : Finite I
  chart : I → S.Located e
  compatible : ∀ i j, (chart i).P.Compatible (chart j).P
  separated : ∀ i, (chart i).P.Separated
  compact : ∃ K : I → Set ComplexModel, (∀ i, IsCompact (K i) ∧ K i ⊆ (chart i).P.domain) ∧
    ∀ᶠ t in 𝓝 (S.centre e), ∀ x : S.Regular, S.baseX x ≠ 0 → S.readBase e x = t →
      ∃ i z, z ∈ K i ∧ z ∈ (chart i).P.live ∧ (chart i).P.param z = x


namespace Disc
variable {S} {j : Fin 6} (D : S.Disc j)

theorem transfer {p : ℂ → Prop} (h : ∀ᶠ q in 𝓝 (0 : ℂ), p (D.φ q)) :
    ∀ᶠ t in 𝓝 (S.centre (some j)), p t := by
  have hh := D.hol 0 (Metric.mem_ball_self D.pos)
  change ∀ᶠ t in 𝓝 (Sheet.omitted (S.M.index j)), p t
  rw [← D.center,← hh.1.hasStrictDerivAt.map_nhds_eq hh.2.1]
  exact h

theorem punctured {q} (hq : q ∈ Metric.ball 0 D.r) {x : S.Regular}
    (hx : S.baseX x ≠ 0) (he : S.readBase (some j) x = D.φ q) :
    q ≠ 0 ∧ ∃ w, D.point q w = x := by
  have hn : q ≠ 0 := fun h => S.avoids _ hx (he.trans (by rw [h,D.center]; rfl))
  exact ⟨hn,D.point_surj hq hn he⟩

theorem at_node {x} (h : node x ∈ Metric.ball 0 D.r) : ContinuousAt (D.φ ∘ node) x :=
  (D.hol _ h).1.continuousAt.comp node_cont.continuousAt

theorem at_centre {x} (h : ¬node x ≠ 0) : (D.φ ∘ node) x = S.centre (some j) := by
  rw [Function.comp_apply,not_not.mp h,D.center]
  rfl

def simpleChart : S.Located (some j) where
  P := D.nodal
  base := D.φ ∘ node
  continuousAt _ h := D.at_node h
  fits _ hx hn := D.simple_fits hx hn
  nonzero _ hx hn := (D.nodal_base hx hn).2
  onLive _ hx hn := (D.nodal_base hx hn).1
  boundary _ _ h := D.at_centre h

def simpleFill (hw : width j = 1) : S.Filling (some j) where
  I := Unit
  finite := inferInstance
  chart _ := D.simpleChart
  compatible _ _ := D.nodal_compatible hw
  separated _ := D.nodal_separated hw
  compact := by
    refine ⟨fun _ => D.nodalBox,fun _ => ⟨D.nodalBox_compact,D.nodalBox_sub⟩,D.transfer ?_⟩
    filter_upwards [D.nodal_reps hw,Metric.ball_mem_nhds (0 : ℂ) D.pos] with q hr hq x hx he
    obtain ⟨hn,w,hw'⟩ := D.punctured hq hx he
    obtain ⟨z,hz,hz',he'⟩ := hr hn w
    exact ⟨(),z,hz,show node z ≠ 0 by rwa [hz'],he'.trans hw'⟩

end Disc

open Wide

def Disc.wideChart {S : Six} (D : S.Disc 5) (θ : Wide.Angle S) (i : Bool) :
    S.Located (some 5) where
  P := θ.patch D i
  base := D.φ ∘ node
  continuousAt _ h := D.at_node h.1
  fits _ hx hn := θ.face_fits D i hx.1 hn hx.2
  nonzero _ hx hn := (θ.face_base D i hx hn).2
  onLive _ hx hn := (θ.face_base D i hx hn).1
  boundary _ _ h := D.at_centre h

def Disc.wideFill {S : Six} (D : S.Disc 5) (θ : Wide.Angle S) : S.Filling (some 5) where
  I := Bool
  finite := inferInstance
  chart := D.wideChart θ
  compatible := θ.compatible D
  separated := θ.separated D
  compact := by
    refine ⟨fun _ => θ.box D,fun i => ⟨θ.box_compact D,θ.box_sub D i⟩,D.transfer ?_⟩
    filter_upwards [θ.reps D,Metric.ball_mem_nhds (0 : ℂ) D.pos] with q hr hq x hx he
    obtain ⟨hn,w,hw⟩ := D.punctured hq hx he
    obtain ⟨i,z,hz,hz',he'⟩ := hr hn w
    exact ⟨i,z,hz,show node z ≠ 0 by rwa [hz'],he'.trans hw⟩

theorem cusp_fillings (j : Fin 6) : Nonempty (S.Filling (some j)) := by
  cases j using Fin.lastCases with
  | last => exact ⟨(S.exists_disc 5).some.wideFill (angle_exists S).some⟩
  | cast i => exact ⟨(S.exists_disc i.castSucc).some.simpleFill (by simp [width])⟩

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Marking.index_injective
#print axioms S3xS3.Analysis.Six.Located.compatible
#print axioms S3xS3.Analysis.Six.Disc.simpleFill
#print axioms S3xS3.Analysis.Six.Disc.wideFill
#print axioms S3xS3.Analysis.Six.cusp_fillings
