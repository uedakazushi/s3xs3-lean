module
public import ZeroSection
public import Mathlib.Analysis.Normed.Module.Connected

/-! A simultaneous lift over the marked vector spaces away from the translated fibre. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period

def rise (w : ℂ) : U := ⟨⟨w.re, Real.exp w.im⟩,Real.exp_pos _⟩

theorem rise_cont : Continuous rise := by
  have h (w : ℂ) : (rise w).val =
      (w.re : ℂ) + (Real.exp w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [rise,-Complex.ofReal_exp]
  unfold rise
  apply Continuous.subtype_mk
  exact ((Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp Complex.continuous_im)).mul
      continuous_const)).congr (fun w => (h w).symm)

theorem rise_bijective : Function.Bijective rise := by
  constructor
  · intro x y h
    have he := congrArg (fun z : U => z.val) h
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    exact Complex.ext hr (Real.exp_injective hi)
  · intro z
    exact ⟨⟨z.val.re,Real.log z.val.im⟩,Subtype.ext
      (Complex.ext rfl (Real.exp_log (show 0 < z.val.im from z.property)))⟩

namespace Six
variable (S : Six)

def active := {z : U | S.M.base.x (halfPlane.symm z) ≠ 0}

def vectors := S.active ×ˢ (univ : Set (ℂ × ℂ))

theorem active_iff (z : U) (w : ℂ × ℂ) :
    z ∈ S.active ↔ S.raw z w ∈ S.coreSet := Iff.rfl

theorem active_open : IsOpen S.active :=
  isOpen_ne_fun (S.M.base.continuous_x.comp halfPlane.symm.continuous) continuous_const

theorem vectors_open : IsOpen S.vectors := S.active_open.prod isOpen_univ

theorem active_path : IsPathConnected S.active := by
  have h : S.activeᶜ.Countable := by
    obtain ⟨z,hz⟩ := S.M.base.hits (w := 0) (by
      change Belyi.D.eval 0 ≠ 0
      norm_num [Belyi.D])
    refine (Set.countable_range (fun g : Γ => halfPlane (g • z))).mono ?_
    intro w hw
    have he : S.M.base.x (halfPlane.symm w) = 0 := not_not.mp hw
    obtain ⟨g,hg,-⟩ := S.M.unique_move (he.trans hz.symm)
    exact ⟨g, (congrArg halfPlane hg).trans (halfPlane.apply_symm_apply w)⟩
  have hc := (h.preimage rise_bijective.1).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  rw [preimage_compl,compl_compl] at hc
  simpa only [image_preimage_eq _ rise_bijective.2] using hc.image rise_cont

theorem vectors_connected : IsPreconnected S.vectors :=
  S.active_path.isConnected.isPreconnected.prod isPreconnected_univ

theorem baseT_raw_cont : ContinuousOn (fun z : U => S.baseT (S.raw z 0)) S.active :=
  (S.M.base.continuous_x.comp halfPlane.symm.continuous).continuousOn.inv₀ fun _ hz => hz

theorem marked_cont : ContinuousOn (fun a : U × (ℂ × ℂ) => S.embed (S.raw a.1 a.2)) S.vectors :=
  (show ContinuousOn S.embed S.coreSet from fun _ hx => (S.embed_cont hx).continuousWithinAt).comp
    S.raw_local.continuous.continuousOn (fun _ h => h.1)

variable {Y : Type*} [TopologicalSpace Y]

structure VectorLift (p : Y → S.Model) where
  cover : IsCoveringMap p
  get : U → ℂ × ℂ → Y
  cont : ContinuousOn (fun a : U × (ℂ × ℂ) => get a.1 a.2) S.vectors
  proj : ∀ z ∈ S.active, ∀ w, p (get z w) = S.embed (S.raw z w)
  origin : ∀ z ∈ S.active, ∀ t ∈ S.active,
    S.baseT (S.raw z 0) = S.baseT (S.raw t 0) → get z 0 = get t 0


theorem vector_lift {p : Y → S.Model} (hp : IsCoveringMap p)
    {y : Y} (hy : p y = S.zeroSection 0) : Nonempty (S.VectorLift p) := by
  obtain ⟨F,hF,hpF,-⟩ := S.lift_zero hp hy
  let f := fun a : U × (ℂ × ℂ) => F (S.baseT (S.raw a.1 0))
  let H := fun (t : unitInterval) (a : U × (ℂ × ℂ)) =>
    S.embed (S.raw a.1 (t.val • a.2))
  have hf : ContinuousOn f S.vectors := hF.comp_continuousOn
    (S.baseT_raw_cont.comp continuous_fst.continuousOn fun a ha => ha.1)
  have hH : Continuous (fun a : unitInterval × S.vectors => H a.1 a.2) := by
    have hc : Continuous (fun a : unitInterval × S.vectors => a.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine S.marked_cont.comp_continuous (hc.fst.prodMk
      ((continuous_subtype_val.comp continuous_fst).smul hc.snd)) ?_
    intro a
    exact ⟨a.2.property.1,trivial⟩
  have h₀ (a) (ha : a ∈ S.vectors) : H 0 a = p (f a) := by
    simp only [H,f,hpF,show (0 : unitInterval).val = 0 from rfl,zero_smul]
    exact (S.zeroSection_raw a.1 ha.1).symm
  obtain ⟨K,hK,hpK,hK₀⟩ := Lifts.deform hp H hH hf h₀
  have hone (a) (ha : a ∈ S.vectors) : p (K 1 a) = S.embed (S.raw a.1 a.2) := by
    rw [hpK _ _ ha]; simp [H]
  have hzero (z) (hz : z ∈ S.active) : K 1 (z,0) = F (S.baseT (S.raw z 0)) := by
    have h : (z,0) ∈ S.vectors := ⟨hz,trivial⟩
    have hk : (fun t => K t (z,0)) = fun _ => f (z,0) := by
      refine hp.eq_of_comp_eq (Lifts.time hK h) continuous_const ?_ 0 (hK₀ _ h)
      funext t
      simp only [Function.comp_apply,hpK t _ h,← h₀ _ h,H,smul_zero]
    exact congr_fun hk 1
  refine ⟨hp,fun z w => K 1 (z,w),Lifts.endpoint hK 1,fun z hz w => hone _ ⟨hz,trivial⟩,?_⟩
  intro z hz t ht he
  rw [hzero z hz,hzero t ht,he]


namespace VectorLift
variable {S} {p : Y → S.Model} (L : S.VectorLift p)

theorem get_cont {z} (hz : z ∈ S.active) : Continuous (L.get z) :=
  L.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz,trivial⟩)

theorem get_at {z} (hz : z ∈ S.active) (w) :
    ContinuousAt (fun a : U × (ℂ × ℂ) => L.get a.1 a.2) (z,w) :=
  L.cont.continuousAt (S.vectors_open.mem_nhds ⟨hz,trivial⟩)

/-- No monodromy is introduced by changing the marking, as the lift
already agrees on the zero section. -/
theorem get_change {z t} (hz : z ∈ S.active) (ht : t ∈ S.active)
    (g : Γ) (he : baseMap g.val z = t) (w : ℂ × ℂ) :
    L.get t (S.fibreMap g z w) = L.get z w := by
  have hc : Continuous (S.fibreMap g z) := by
    unfold fibreMap shear
    exact continuous_fst.prodMk ((continuous_snd.div_const _).add (continuous_const.mul continuous_fst))
  have hh (u) : S.raw t (S.fibreMap g z u) = S.raw z u := by rw [← he,S.raw_smul]
  apply congr_fun (L.cover.eq_of_comp_eq ((L.get_cont ht).comp hc) (L.get_cont hz) ?_ 0 ?_) w
  · funext u
    simp only [Function.comp_apply,L.proj _ ht,L.proj _ hz,hh]
  · have h := hh 0
    simp only [Function.comp_apply,S.fibre_zero] at h ⊢
    exact L.origin _ ht _ hz (congrArg S.baseT h)

end VectorLift

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.active_path
#print axioms S3xS3.Analysis.Six.vector_lift
#print axioms S3xS3.Analysis.Six.VectorLift.get_change
