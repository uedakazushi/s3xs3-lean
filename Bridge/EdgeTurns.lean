module
public import EdgeCharts
public import DiscDefect

/-! Vanishing of logarithmic periods from primitives on transverse discs. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Radius
local notation "I" => unitInterval
local notation "W" => ℂ × ℂ
variable {M Y Z G : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup G] [T2Space M] {R : Radius} {ω : Two M G}
  {P : Set M} {B : One M G}

theorem disk_ext {f g : C(R.disk,M)} (h : f.comp R.q = g.comp R.q) : f = g := by
  apply ContinuousMap.ext
  intro q
  refine R.dense_off (f := f.comp (.fst)) (g := g.comp (.fst)) ?_ (q,0)
  rintro ⟨r,w⟩ hr
  obtain ⟨z,rfl⟩ := R.q_surj (q := r) hr
  exact DFunLike.congr_fun h z

theorem Matches.turn [PathConnectedSpace Z] {H : C(Z,Y)} {f : C(Y,M)}
    {c : One Y G} {a : Z → G} {p : C(R.logs,M)} (h : R.Matches ω B p)
    (hc : Primitive ω f c) (ha : Cochains.Rel (pull (f.comp H) B) c H a)
    (u : C(Z,Z)) (hu : ∀ z, H (u z) = H z) (j : C(R.logs,Z)) (J : C(R.disk,Y))
    (hJ : ∀ z, H (j z) = J (R.q z)) (hj : ∀ z, j (R.wind z) = u (j z))
    (hp : ∀ z, p z = f (H (j z))) (z : Z) : a (u z) = a z := by
  obtain ⟨F,d,hF,hd,he⟩ := h
  have hf : F = f.comp J := by
    apply disk_ext (R := R)
    rw [hF]
    exact ContinuousMap.ext fun t ↦ (hp t).trans (congrArg f (hJ t))
  subst F
  obtain ⟨b,hb⟩ := hd.relate hc J (fun _ ↦ rfl)
  have h' : Cochains.Rel (pull p B) c (H.comp j) (fun t ↦ b (R.q t)) := by
    intro e
    rw [← he,show H.comp j = J.comp R.q from ContinuousMap.ext hJ]
    exact hb (R.q.comp e)
  have h'' : Cochains.Rel (pull p B) c (H.comp j) (fun t ↦ a (j t)) := by
    rw [show p = (f.comp H).comp j from ContinuousMap.ext hp]
    exact fun e ↦ ha (j.comp e)
  let t := Classical.arbitrary R.logs
  have hu' : Cochains.Rel (pull (f.comp H) B) c H (fun x ↦ a (u x)) := by
    intro e
    have hw := ha (u.comp e)
    change c ((H.comp u).comp e) - B ((f.comp (H.comp u)).comp e) = _ at hw
    rw [show H.comp u = H from ContinuousMap.ext hu] at hw
    exact hw
  have ht := h''.diff h' (R.wind t) t
  rw [R.q_wind,hj] at ht
  exact sub_eq_zero.mp ((hu'.diff ha z (j t)).trans
    (sub_eq_zero.mpr (sub_left_inj.mp ht)))

theorem smooth_along {f : C(R.Solid,M)} (hp : ∀ y, f y ∈ P ↔ y.1.val ≠ 0)
    (hω : Solvable ω) (hb : OnSet ω B P) {p : C(R.logs,M)} (h : R.Matches ω B p)
    (hf : ∀ z, p z = f (R.q z,0)) : Along P ω B f := by
  obtain ⟨c,hc⟩ := hω _ f
  let H : C(R.Cylinder,R.Solid) := R.q.prodMap (.id _)
  apply Along.of_lift (H := H) hb hc (fun z ↦ (hp _).mpr (E_ne z.1.val))
  · let _ := contract_I
    let _ : LocallyPathConnectedSpace I :=
      (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
    intro g hg
    obtain ⟨u,hu⟩ := R.lift ⟨fun t ↦ (g t).1.val,by fun_prop⟩
      (fun t ↦ (g t).1.property) (fun t ↦ (hp _).mp (hg t))
    exact ⟨u.prodMk ((ContinuousMap.snd).comp g),ContinuousMap.ext fun t ↦
      Prod.ext (Subtype.ext (hu t)) rfl⟩
  intro a ha
  have hw : ∀ z, a (R.turn z) = a z := h.turn hc ha R.turn
    (fun z ↦ Prod.ext (R.q_wind z.1) rfl) (R.spine 0)
    ((ContinuousMap.id _).prodMk (.const _ 0)) (fun _ ↦ rfl) (fun _ ↦ rfl) hf
  choose d hd using fun w : W ↦ R.through_q (fun z ↦ a (z,w)) (fun z ↦ hw (z,w))
  exact ⟨fun y ↦ d y.2 y.1.val,fun z ↦ hd z.2 z.1⟩

end Radius

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Radius.disk_ext
#print axioms S3xS3.Analysis.Radius.Matches.turn
#print axioms S3xS3.Analysis.Radius.smooth_along
