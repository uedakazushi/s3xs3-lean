module
public import Nontrivial
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The marked coordinate is the universal covering of the affine line
minus the five finite poles. Elliptic points are included. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon.Belyi SphereSixComplex.Periods
open SphereSixComplex.Periods.ExactNormalizedModularJTau
local notation "pencil" => Decagon.Belyi.J

def baseSet := {w : ℂ | D.eval w ≠ 0}
theorem base_open : IsOpen baseSet := isOpen_ne_fun D.differentiable.continuous continuous_const

theorem regular_dense : Dense (pencil ⁻¹' regular) := by
  have hA : {x : ℂ | A.eval x = 0}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_A]; decide)
  have hB : {x : ℂ | B.eval x = 0}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_B]; decide)
  have hD : {x : ℂ | D.eval x = 0}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_D]; decide)
  have hd := Set.Countable.dense_compl ℂ ((hA.union hB).union hD).countable
  refine hd.mono ?_
  intro x hx
  have hd : D.eval x ≠ 0 := fun h => hx (Or.inr h)
  rw [mem_preimage,regular_iff]
  exact ⟨fun h => hx (.inl (.inl ((zero_iff hd).mp h))),
    fun h => hx (.inl (.inr ((one_iff hd).mp h)))⟩

private theorem scale_exists {u v x : ℂ} (hd : D.eval x ≠ 0) (hs : (u,v) ∈ smooth)
    (he : pencil x = invariant (u,v)) : ∃ s, scaled (x,s) = (u,v) := by
  change 4 * u ^ 3 - v ^ 2 ≠ 0 at hs
  have hq := Q_ne hd
  rw [eval_Q] at hq
  by_cases hu : u = 0
  · subst u
    have ha := (zero_iff hd).mp (show pencil x = 0 by rw [he]; simp [invariant])
    have hb : B.eval x ≠ 0 := by intro h; simp [ha,h] at hq
    have hv : v ≠ 0 := by intro h; simp [h] at hs
    obtain ⟨s,h⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {s : ℂ | s^3 = v / B.eval x} by
      rw [card_pow (by decide) (div_ne_zero hv hb)]; decide)).1
    exact ⟨s,Prod.ext (by simp [scaled,ha]) ((eq_div_iff hb).mp h)⟩
  by_cases hv : v = 0
  · subst v
    have hb := (one_iff hd).mp (show pencil x = 1 by rw [he]; simp [invariant,delta,hu])
    have ha : A.eval x ≠ 0 := by intro h; simp [hb,h] at hq
    obtain ⟨s,h⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {s : ℂ | s^2 = u / A.eval x} by
      rw [card_pow (by decide) (div_ne_zero hu ha)]; decide)).1
    exact ⟨s,Prod.ext ((eq_div_iff ha).mp h) (by simp [scaled,hb])⟩
  exact (unique_scale (p := (u,v)) hs hu hv he).exists

theorem Sheet.hits (F : Sheet) {w} (hw : w ∈ baseSet) : ∃ z, F.x z = w := by
  obtain ⟨z,hz⟩ := Sheet.uniformization.coordinate_isQuotientMap.surjective (pencil w)
  obtain ⟨s,hs⟩ := scale_exists (x := w) hw (u := (eisenstein z).1) (v := (eisenstein z).2)
    (eisenstein_mem z) (by rw [Prod.eta, invariant_eisenstein,hz])
  obtain ⟨G,hG⟩ := (Sheet.evalEquiv z).surjective ⟨(w,s),hs⟩
  obtain ⟨g,rfl⟩ := Sheet.transitive F G
  exact ⟨g • z,congrArg Prod.fst (congrArg Subtype.val hG)⟩

theorem Sheet.open_x (F : Sheet) : IsOpenMap F.x := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  have h := (F.analytic_coord z (coe_mem z)).hasStrictDerivAt.map_nhds_eq
    (F.deriv_ne (coe_mem z))
  rw [← isOpenEmbedding_coe.map_nhds_eq z,Filter.map_map] at h
  simpa [Function.comp_def,h] using h.symm.le

instance Γ_continuous : ContinuousConstSMul Γ ℍ where
  continuous_const_smul g := continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g.val)

instance Γ_proper : ProperlyDiscontinuousSMul Γ ℍ where
  finite_disjoint_inter_image {K L} hK hL := by
    let E := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range
    have h : {g : E | ((g • ·) '' K ∩ L).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hL
    have hj : Function.Injective (fun g : Γ => sl2zToSLRZ g.val) :=
      sl2zToSLRZ_injective.comp Subtype.val_injective
    have H := h.preimage hj.injOn
    exact H

instance Γ_properSMul : ProperSMul Γ ℍ :=
  properlyDiscontinuousSMul_iff_properSMul.mp Γ_proper


private theorem linear_eq {a b : ℤ} {z : ℍ} (h : (a : ℂ) * z + b = 0) : a = 0 ∧ b = 0 := by
  have him := congrArg Complex.im h
  simp at him
  have ha : a = 0 := him.resolve_right z.im_pos.ne'
  simp [ha] at h
  exact ⟨ha,h⟩

theorem Γ_free {g : ModularMatrix} (hg : g ∈ Γ) {z : ℍ} (hz : g • z = z) : g = 1 := by
  obtain ⟨S⟩ := Six.exists_six
  have hs := Sheet.fixed_denom (S.M.invariant hg) hz
  rw [ModularGroup.denom_apply] at hs
  change botRow g z ^ 2 = 1 at hs
  have hr := S.R.weight hg z (coe_mem z)
  rw [mob_coe,hz,pow_succ,hs,one_mul] at hr
  have hd : botRow g z = 1 :=
    mul_left_cancel₀ (S.R.ne _ (coe_mem z)) (hr.symm.trans (mul_one _).symm)
  have ht := mob_times g (coe_mem z)
  rw [mob_coe,hz,hd,mul_one] at ht
  obtain ⟨ha,hb⟩ := linear_eq (a := g.val 0 0 - 1) (b := g.val 0 1) (z := z) (by
    push_cast
    unfold topRow at ht
    linear_combination -ht)
  obtain ⟨hc,hd'⟩ := linear_eq (a := g.val 1 0) (b := g.val 1 1 - 1) (z := z) (by
    push_cast
    unfold botRow at hd
    linear_combination hd)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_zero.mp ha,hb,hc,sub_eq_zero.mp hd']

instance Γ_cancel : IsCancelSMul Γ ℍ where
  right_cancel' g h z he := by
    symm
    apply inv_mul_eq_one.mp
    apply Subtype.ext
    exact Γ_free (h⁻¹*g).property (z := z)
      (show (h⁻¹*g) • z = z by rw [mul_smul,he,inv_smul_smul])

namespace Marking
variable (M : Marking)

def projection (z : ℍ) : baseSet := ⟨M.base.x z,M.base.avoid z⟩

theorem projection_open : IsOpenQuotientMap M.projection := by
  refine ⟨?_,M.base.continuous_x.subtype_mk _,M.base.open_x.codRestrict _⟩
  intro w
  obtain ⟨z,hz⟩ := M.base.hits w.property
  exact ⟨z,Subtype.ext hz⟩

theorem regular_orbit {z w : ℍ} (he : M.base.x z = M.base.x w)
    (hr : pencil (M.base.x w) ∈ regular) : z ∈ MulAction.orbit Γ w := by
  have hj : normalizedModularJCoordinate w = normalizedModularJCoordinate z := by
    rw [← M.base.j_eq w,← M.base.j_eq z,he]
  obtain ⟨g,hg⟩ := (Sheet.uniformization.coordinate_eq_iff_orbit w z).mp hj
  change g • w = z at hg
  have h : M.base.act g = M.base := by
    rw [M.base.j_eq] at hr
    exact Sheet.ext_x hr (by rw [Sheet.x_act,hg,he])
  rcases (M.stabilizer g).mp h with hm|hm
  · exact MulAction.mem_orbit_iff.mpr ⟨⟨g,hm⟩,hg⟩
  · exact MulAction.mem_orbit_iff.mpr ⟨⟨-g,hm⟩,(ModularGroup.SL_neg_smul g w).trans hg⟩


theorem orbit {z w : ℍ} : M.base.x z = M.base.x w ↔ z ∈ MulAction.orbit Γ w := by
  constructor
  · intro he
    let π : ℍ → Quotient (MulAction.orbitRel Γ ℍ) := Quotient.mk _
    have hπ : Continuous π := continuous_quotient_mk'
    suffices π z = π w from Quotient.exact this
    by_contra hn
    obtain ⟨U₁,U₂,hU,hV,hz,hw,hdis⟩ := t2_separation hn
    have ho := (M.base.open_x _ (hU.preimage hπ)).inter (M.base.open_x _ (hV.preimage hπ))
    have hs : (M.base.x '' (π ⁻¹' U₁) ∩ M.base.x '' (π ⁻¹' U₂)).Nonempty :=
      ⟨M.base.x w,⟨z,hz,he⟩,w,hw,rfl⟩
    obtain ⟨_,⟨⟨z',hz',rfl⟩,⟨w',hw',he'⟩⟩,hr⟩ := regular_dense.inter_open_nonempty _ ho hs
    have h : π w' = π z' := Quotient.sound (M.regular_orbit he' hr)
    exact Set.disjoint_left.mp hdis hz' (h ▸ (show π w' ∈ U₂ from hw'))
  · intro h
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact congrArg (fun F : Sheet => F.x w) (M.invariant g.property)

/-- Actual quotient covering, over the entire punctured sphere. -/
theorem covering : IsQuotientCoveringMap M.projection Γ :=
  M.projection_open.isQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (fun {_ _} => Subtype.ext_iff.trans M.orbit)

theorem unique_move {z w : ℍ} (he : M.base.x z = M.base.x w) :
    ∃! g : Γ, g • w = z := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (M.orbit.mp he)
  exact ⟨g,hg,fun h hh => IsCancelSMul.right_cancel' h g w (hh.trans hg.symm)⟩

end Marking

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Sheet.hits
#print axioms S3xS3.Analysis.Γ_free
#print axioms S3xS3.Analysis.Marking.orbit
#print axioms S3xS3.Analysis.Marking.covering
#print axioms S3xS3.Analysis.Marking.unique_move
