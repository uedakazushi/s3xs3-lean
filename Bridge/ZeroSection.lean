module
public import EndMaps

/-! Continuous extension of the original zero section over the whole affine T-plane. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period

namespace Six
variable (S : Six)

theorem fibre_zero (g : Γ) (z : ℂ) : S.fibreMap g z 0 = 0 := by
  ext <;> simp [fibreMap,shear]

/-- The zero in the marked group, as a function of x on the regular base. -/
def origin (b : ℂ) := S.raw (halfPlane (Function.invFun S.M.base.x b)) 0

theorem origin_raw (z : U) : S.origin (S.M.base.x (halfPlane.symm z)) = S.raw z 0 := by
  let w := Function.invFun S.M.base.x (S.M.base.x (halfPlane.symm z))
  have hw : S.M.base.x w = S.M.base.x (halfPlane.symm z) :=
    Function.invFun_eq ⟨_,rfl⟩
  obtain ⟨g,hg,-⟩ := S.M.unique_move hw
  have hb : baseMap g.val z = halfPlane w :=
    halfPlane.symm.injective ((baseMap_smul g.val z).trans (hg.trans (halfPlane.symm_apply_apply w).symm))
  have he := S.raw_smul g z 0
  rw [S.fibre_zero,hb] at he
  exact he

theorem origin_x (z : ℍ) : S.origin (S.M.base.x z) = S.raw (halfPlane z) 0 :=
  S.origin_raw (halfPlane z)

theorem origin_base {b : ℂ} (hb : b ∈ baseSet) : S.baseX (S.origin b) = b := by
  obtain ⟨z,rfl⟩ := S.M.base.hits hb
  rw [S.origin_x]
  rfl

theorem origin_cont {b : ℂ} (hb : b ∈ baseSet) : ContinuousAt S.origin b := by
  obtain ⟨z,rfl⟩ := S.M.base.hits hb
  have hc : Continuous (fun w : ℍ => S.raw (halfPlane w) 0) :=
    S.raw_local.continuous.comp (halfPlane.continuous.prodMk continuous_const)
  rw [ContinuousAt,S.origin_x]
  apply Tendsto.mono_left _ (isOpenMap_iff_nhds_le.mp S.M.base.open_x z)
  rw [tendsto_map'_iff]
  exact (hc.tendsto z).congr (fun w => (S.origin_x w).symm)

open Classical in
/-- Here the base coordinate is T, so the point of logarithmic translation
does not occur. Choose the disc extensions at the six removed values. -/
def zeroSection (t : ℂ) : S.Model :=
  if h : ∃ j, t = S.centre (some j) then (S.zero_disc h.choose).choose 0
  else S.embed (S.origin t⁻¹)

theorem zeroSection_open {t} (h : ∀ j, t ≠ S.centre (some j)) :
    S.zeroSection t = S.embed (S.origin t⁻¹) := by
  rw [zeroSection,dite_eq_right (not_exists.mpr h)]

theorem zeroSection_raw (z : U) (hn : S.baseX (S.raw z 0) ≠ 0) :
    S.zeroSection (S.baseT (S.raw z 0)) = S.embed (S.raw z 0) := by
  rw [S.zeroSection_open (fun j => S.avoids_cusp j hn),baseT,inv_inv]
  exact congrArg S.embed (S.origin_raw z)

theorem zeroSection_center (j) : S.zeroSection (S.centre (some j)) = (S.zero_disc j).choose 0 := by
  have h : ∃ k, S.centre (some j) = S.centre (some k) := ⟨j,rfl⟩
  have he : j = h.choose := S.M.index_injective (Sheet.distinct h.choose_spec)
  rw [zeroSection,dite_eq_left h]
  exact congrArg (fun k => (S.zero_disc k).choose 0) he.symm

theorem zeroSection_disc (j) {q} (hq : q ∈ Metric.ball 0 (S.disc j).r) :
    S.zeroSection ((S.disc j).φ q) = (S.zero_disc j).choose q := by
  by_cases hq' : q = 0
  · rw [hq',(S.disc j).center]
    exact S.zeroSection_center j
  obtain ⟨he,hn⟩ := (S.disc j).point_base hq hq' 0
  rw [(S.zero_disc j).choose_spec.2 q hq hq',← he]
  unfold Disc.point collar at hn ⊢
  rw [show ∀ j t, ungauge j t 0 = 0 by intros; ext <;> simp [ungauge]] at hn ⊢
  exact S.zeroSection_raw _ hn

theorem zeroSection_cont : Continuous S.zeroSection := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : ∃ j, t = S.centre (some j)
  · obtain ⟨j,rfl⟩ := h
    let D := S.disc j
    have h₀ := Metric.mem_ball_self (x := (0 : ℂ)) D.pos
    rw [ContinuousAt,S.zeroSection_center]
    intro v hv
    apply D.transfer
    filter_upwards [(S.zero_disc j).choose_spec.1 0 h₀ hv,Metric.ball_mem_nhds 0 D.pos] with q hq hq'
    rwa [S.zeroSection_disc j hq']
  have hn := not_exists.mp h
  obtain ⟨ht,hu⟩ := S.kept_inv hn
  have ho : ∀ᶠ z in 𝓝 t, ∀ j, z ≠ S.centre (some j) :=
    eventually_all.mpr fun j => continuousAt_id.eventually_ne (hn j)
  exact ((S.embed_cont (x := S.origin t⁻¹) (by rw [S.origin_base hu]; exact inv_ne_zero ht)).comp (f := S.origin ∘ Inv.inv)
    ((S.origin_cont hu).comp (continuousAt_id.inv₀ ht))).congr
      (ho.mono fun z hz => (S.zeroSection_open hz).symm)


theorem lift_zero {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model} (hp : IsCoveringMap p)
    {y : Y} (hy : p y = S.zeroSection 0) :
    ∃ F : ℂ → Y, Continuous F ∧ (∀ t, p (F t) = S.zeroSection t) ∧ F 0 = y := by
  obtain ⟨F,⟨hF₀,hF⟩,-⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨S.zeroSection,S.zeroSection_cont⟩ 0 y hy
  exact ⟨F,F.continuous,congr_fun hF,hF₀⟩

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.origin_cont
#print axioms S3xS3.Analysis.Six.zeroSection_raw
#print axioms S3xS3.Analysis.Six.zeroSection_cont
#print axioms S3xS3.Analysis.Six.lift_zero
