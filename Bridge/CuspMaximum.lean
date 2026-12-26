module
public import CuspLimits
public import Mathlib.Analysis.Complex.AbsMax

/-! Maximum modulus for the finite-index group from the marked pencil.
Only the six marked limits are required. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon.Dessin ModularGroup

def Invariant (u : ℂ → ℂ) : Prop :=
  ∀ ⦃h : ModularMatrix⦄, h ∈ Γ → ∀ z ∈ U, u (mob h z) = u z

def Vanishes (u : ℂ → ℂ) (g : ModularMatrix) : Prop :=
  Tendsto (fun z : ℍ => u ↑(g • z : ℍ)) atImInfty (𝓝 0)

variable {u : ℂ → ℂ} {g h : ModularMatrix}

theorem Invariant.representatives (hu : Invariant u) (M : Marking)
    (he : M.base.act g = M.base.act h) (z : ℍ) :
    u ↑(g • z : ℍ) = u ↑(h • z : ℍ) := by
  have hg : M.base.act (g*h⁻¹) = M.base := by
    rw [Sheet.act_mul,he,Sheet.act_cancel]
  rcases (M.stabilizer _).mp hg with hm|hm
  · have r := hu hm _ (coe_mem (h • z))
    rwa [mob_coe,mul_smul,inv_smul_smul] at r
  · have r := hu hm _ (coe_mem (h • z))
    rwa [mob_coe,SL_neg_smul,mul_smul,inv_smul_smul] at r

theorem Invariant.transfer (hu : Invariant u) (M : Marking)
    (he : M.base.act g = M.base.act h) (hh : Vanishes u h) : Vanishes u g :=
  Tendsto.congr (fun z => (hu.representatives M he z).symm) hh

theorem Vanishes.turn (h : Vanishes u g) : Vanishes u (g * T⁻¹) := by
  have h' := (show Tendsto (fun z : ℍ => u ↑(g • z : ℍ)) atImInfty (𝓝 0) from h).comp (Sheet.translate_infty (-1))
  apply h'.congr
  intro z
  simp only [Function.comp_apply,mul_smul]
  rw [show T⁻¹ = T ^ (-1 : ℤ) by simp, modular_T_zpow_smul]
  simp

theorem Invariant.vanishes (hu : Invariant u) (M : Marking)
    (h6 : ∀ j, Vanishes u (cuspFrame j)) (i : Dart) : Vanishes u (frame i) := by
  have move (k : Dart) (hk : Vanishes u (frame k)) : Vanishes u (frame (turn k)) := by
    apply hu.transfer M _ hk.turn
    rw [Sheet.act_mul,M.reps,M.reps,M.move]
  have h0 : Vanishes u (frame (wide 0)) := move 3 (move 6 (h6 5))
  rcases all_darts i with ⟨j,rfl⟩|⟨j,rfl⟩
  · induction j using Fin.induction with
    | zero => exact h0
    | succ k ih =>
      rw [show k.succ = k.castSucc + 1 from
        (by decide +kernel : ∀ j : Fin 18, j.succ = j.castSucc + 1) k,← nineteen]
      exact move _ ih
  · simpa only [cuspFrame,vertex,Fin.lastCases_castSucc] using h6 j.castSucc

/-- Truncate a finite number of translates of the standard modular domain.
Adjoining the test point avoids a nonemptiness condition on the truncation. -/
theorem Invariant.maximum (hu : Invariant u) (hf : DifferentiableOn ℂ u U)
    (hv : ∀ i, Vanishes u (frame i)) {x : ℂ} (hx : x ∈ U) (hn : u x ≠ 0) :
    ∃ y ∈ U, IsMaxOn (norm ∘ u) U y := by
  have hev : ∀ᶠ z : ℍ in atImInfty, ∀ i, ‖u ↑(frame i • z : ℍ)‖ < ‖u x‖ := by
    rw [eventually_all]
    exact fun i => (show Tendsto (fun z : ℍ => u ↑(frame i • z : ℍ)) atImInfty (𝓝 0)
      from hv i).norm.eventually_lt_const (by simpa using norm_pos_iff.mpr hn)
  obtain ⟨b,hb⟩ := (atImInfty_mem _).mp hev
  let K (i : Dart) := (fun z : ℍ => ((frame i • z : ℍ) : ℂ)) '' truncatedFundamentalDomain b
  let D := insert x (⋃ i, K i)
  have hc : IsCompact D := by
    apply IsCompact.insert
    apply isCompact_iUnion
    intro i
    exact (isCompact_truncatedFundamentalDomain _).image
      (isEmbedding_coe.continuous.comp (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (frame i))))
  have hs : D ⊆ U := by
    rintro z (rfl|hz)
    · exact hx
    obtain ⟨i,t,-,rfl⟩ := mem_iUnion.mp hz
    exact coe_mem _
  have hx' : x ∈ D := mem_insert _ _
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hx'⟩ (hf.continuousOn.norm.mono hs)
  refine ⟨y,hs hy,?_⟩
  intro z hz
  let w := ofComplex z
  obtain ⟨r,hr⟩ := exists_smul_mem_fd w
  obtain ⟨i,k,hk,he⟩ := factor r⁻¹
  have heq : u z = u ↑(frame i • (r • w) : ℍ) := by
    have he' : k • (frame i • (r • w)) = w := by
      rw [← mul_smul]
      rcases he with he|he
      · rw [← he,inv_smul_smul]
      · rw [← SL_neg_smul,← he,inv_smul_smul]
    have H := hu hk _ (coe_mem (frame i • (r • w)))
    rw [mob_coe,he',coe_of_mem hz] at H
    exact H
  change ‖u z‖ ≤ ‖u y‖
  rw [heq]
  rcases le_total b (r • w).im with hl|hl
  · exact (hb _ hl i).le.trans (hm hx')
  exact hm (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,r • w,⟨hr,hl⟩,rfl⟩))

theorem Invariant.zero (hu : Invariant u) (hf : DifferentiableOn ℂ u U)
    (h6 : ∀ j, Vanishes u (cuspFrame j)) : ∀ x ∈ U, u x = 0 := by
  intro x hx
  by_contra hn
  obtain ⟨M⟩ := Marking.exists_marking
  obtain ⟨y,hy,hm⟩ := hu.maximum hf (hu.vanishes M h6) hx hn
  have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hf hy hm
  have ht : Tendsto (fun z : ℍ => u y) atImInfty (𝓝 0) :=
    Tendsto.congr (fun z => he (coe_mem (cuspFrame 5 • z))) (h6 5)
  exact hn ((he hx).trans (tendsto_nhds_unique tendsto_const_nhds ht))

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Invariant.vanishes
#print axioms S3xS3.Analysis.Invariant.maximum
#print axioms S3xS3.Analysis.Invariant.zero
