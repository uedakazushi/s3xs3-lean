module
public import MarkedCover
public import SphereSixComplex.Prerequisites.Periods.Uniformization.ModularJ.ModularForms
import Mathlib.Analysis.Normed.Module.Connected

/-! The right action on the 24 lifts and transitivity via path lifting. -/

@[expose] public section
noncomputable section
namespace S3xS3.Analysis.Sheet
open Decagon.Belyi SphereSixComplex.Periods SphereSixComplex.TriangleGroup Filter Set
open UpperHalfPlane hiding J
open scoped Topology MatrixGroups Manifold
local notation "E4" => ModularForm.E₄
local notation "E6" => ModularForm.E₆
local notation "SLZ" => MonoidHom.range
  (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)
local notation "j" => normalizedModularJCoordinate

def uniformization := ExactNormalizedModularJTau.exactNormalizedModularJUniformization

theorem basepoint : ∃ z : ℍ, j z ∈ regular := by
  obtain ⟨z,hz⟩ := uniformization.coordinate_isQuotientMap.surjective 2
  exact ⟨z,by rw [hz,regular_iff]; norm_num⟩

theorem ext_x {F G : Sheet} {z : ℍ} (hz : j z ∈ regular)
    (h : F.x z = G.x z) : F = G :=
  (atRegular z hz).injective (Subtype.ext h)

theorem ext_all {F G : Sheet} (h : ∀ z, F.x z = G.x z) : F = G :=
  let ⟨_,hz⟩ := basepoint
  ext_x hz (h _)

theorem j_invariant (g : ModularMatrix) (z : ℍ) : j (g • z) = j z :=
  normalizedModularJCoordinate_invariant g z

theorem four_smul (g : ModularMatrix) (z : ℍ) : E4 (g • z) = denom g z ^ 4 * E4 z := by
  have h := SlashInvariantForm.slash_action_eqn'' (Γ := SLZ) (k := 4) E4
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g,rfl⟩ z
  rw [zpow_ofNat] at h
  exact h

theorem six_smul (g : ModularMatrix) (z : ℍ) : E6 (g • z) = denom g z ^ 6 * E6 z := by
  have h := SlashInvariantForm.slash_action_eqn'' (Γ := SLZ) (k := 6) E6
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g,rfl⟩ z
  rw [zpow_ofNat] at h
  exact h

/-- Retain the transformed scale also at elliptic points. -/
def act (F : Sheet) (g : ModularMatrix) : Sheet where
  lift := ⟨fun z => (F.x (g • z), F.s (g • z) / denom g z ^ 2), by
    have hc : Continuous (fun z : ℍ => g • z) := continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)
    exact (F.continuous_x.comp hc).prodMk ((F.continuous_s.comp hc).div
      (by unfold denom; fun_prop) (fun z => pow_ne_zero _ (denom_ne_zero _ z)))⟩
  equation := by
    funext z
    have hd : denom g z ≠ 0 := denom_ne_zero _ z
    have h₄ := F.four (g • z)
    have h₆ := F.six (g • z)
    rw [four_smul] at h₄
    rw [six_smul] at h₆
    apply Prod.ext
    · change (F.s (g • z) / denom g z ^ 2)^2 * A.eval (F.x (g • z)) = E4 z
      field_simp
      linear_combination h₄
    · change (F.s (g • z) / denom g z ^ 2)^3 * B.eval (F.x (g • z)) = 2 * E6 z
      field_simp
      linear_combination h₆

@[simp] theorem x_act (F : Sheet) (g : ModularMatrix) (z : ℍ) :
    (F.act g).x z = F.x (g • z) := rfl

theorem s_act (F : Sheet) (g : ModularMatrix) (z : ℍ) :
    (F.act g).s z = F.s (g • z) / denom g z ^ 2 := rfl

@[simp] theorem act_one (F : Sheet) : F.act 1 = F := ext_all fun _ => by simp

@[simp] theorem act_neg (F : Sheet) (g : ModularMatrix) : F.act (-g) = F.act g :=
  ext_all fun z => congrArg F.x (ModularGroup.SL_neg_smul g z)

theorem act_mul (F : Sheet) (g h : ModularMatrix) : F.act (g*h) = (F.act g).act h :=
  ext_all fun z => congrArg F.x (mul_smul g h z)

theorem act_cancel (F : Sheet) (g : ModularMatrix) : (F.act g).act g⁻¹ = F := by
  rw [← act_mul,mul_inv_cancel,act_one]

theorem fixed_denom {g : ModularMatrix} {F : Sheet} (h : F.act g = F)
    {z : ℍ} (hz : g • z = z) : denom g z ^ 2 = 1 := by
  have he := F.s_act g z
  rw [h,hz,eq_div_iff (pow_ne_zero _ (denom_ne_zero _ _))] at he
  exact mul_left_cancel₀ (F.s_ne z) (he.trans (mul_one _).symm)

theorem one_fixed : modularOne • ellipticThreeParameter = ellipticThreeParameter := by
  change modularToReal modularOne • ellipticThreeParameter = _
  rw [← rhoTau_g₁]
  exact (rhoTauReal_gOne_fixed_iff ellipticThreeParameter).mpr rfl

theorem two_fixed : modularTwo • UpperHalfPlane.I = UpperHalfPlane.I := by
  change ModularGroup.S • UpperHalfPlane.I = _
  apply UpperHalfPlane.coe_injective
  rw [modular_S_smul]
  norm_num [UpperHalfPlane.I]

def rot (F : Sheet) := F.act modularOne⁻¹
def mate (F : Sheet) := F.act modularTwo⁻¹

theorem rotations (F : Sheet) : rot (rot (rot F)) = F ∧ rot F ≠ F := by
  constructor
  · rw [rot,rot,rot,← act_mul,← act_mul,← mul_assoc,← pow_two,← pow_succ,inv_pow,
      modularOne_pow_three, inv_one,act_one]
  intro h
  have he : F.act modularOne = F := by
    exact (congrArg (fun Y => Y.act modularOne) h.symm).trans
      (by rw [rot,← act_mul, inv_mul_cancel,act_one])
  have hd := fixed_denom he one_fixed
  rw [ModularGroup.denom_apply] at hd
  norm_num [modularOne] at hd
  rcases hd with h|h <;>
    have hi := congrArg Complex.im h <;> norm_num at hi <;>
    exact ellipticThreeParameter.im_pos.ne' hi

theorem two_square : modularTwo * modularTwo = -1 := by
  apply Subtype.ext
  exact ModularGroup.S_mul_S_eq

theorem pairs (F : Sheet) : mate (mate F) = F ∧ mate F ≠ F := by
  constructor
  · rw [mate,mate,← act_mul,← mul_inv_rev,two_square, inv_neg, inv_one,act_neg,act_one]
  intro h
  have he : F.act modularTwo = F := by
    exact (congrArg (fun Y => Y.act modularTwo) h.symm).trans
      (by rw [mate,← act_mul, inv_mul_cancel,act_one])
  have hd := fixed_denom he two_fixed
  change denom ModularGroup.S UpperHalfPlane.I ^ 2 = 1 at hd
  rw [ModularGroup.denom_S] at hd
  norm_num [UpperHalfPlane.I,Complex.I_sq] at hd

theorem turn (F : Sheet) : rot (mate F) = F.act ModularGroup.T⁻¹ := by
  rw [rot,mate,← act_mul,← mul_inv_rev,
    inv_eq_of_mul_eq_one_right modularOne_mul_modularTwo_mul_modularCusp]
  have h : modularCusp = ModularGroup.T⁻¹ := by
    apply Subtype.ext
    rw [ModularGroup.coe_T_inv]
    rfl
  rw [h]


theorem x_regular_connected : IsPathConnected (J ⁻¹' regular) := by
  let W := {x : ℂ | A.eval x = 0} ∪ {x : ℂ | B.eval x = 0} ∪ {x : ℂ | D.eval x = 0}
  have hA : {x : ℂ | A.eval x = 0}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_A]; decide)
  have hB : {x : ℂ | B.eval x = 0}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_B]; decide)
  have hD : {x : ℂ | D.eval x = 0}.Finite :=
    Nat.finite_of_card_ne_zero (by rw [card_zero_D]; decide)
  have hW : W.Finite := (hA.union hB).union hD
  have he : J ⁻¹' regular = Wᶜ := by
    ext x
    by_cases h : D.eval x = 0
    · simp [W,h,regular_iff,J,Q]
    · simp [W,h,regular_iff,zero_iff h,one_iff h]
  rw [he]
  exact hW.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)

/-- Follow a path of affine coordinates with the modular covering and use
uniqueness of its lift through J. This works for every initial sheet. -/
theorem hits_regular (F : Sheet) {y : ℂ} (hy : J y ∈ regular) : ∃ w, F.x w = y := by
  obtain ⟨z,hz⟩ := basepoint
  have hx : F.x z ∈ J ⁻¹' regular := by rw [mem_preimage,F.j_eq]; exact hz
  have hc := x_regular_connected.joinedIn _ hx y hy
  let p : Path (F.x z) y := hc.somePath
  have hp : ∀ t, J (p t) ∈ regular := hc.somePath_mem
  let q : C(unitInterval,ℂ) :=
    ⟨J ∘ p,regular_covering.continuousOn.comp_continuous p.continuous (fun t => hp t)⟩
  have hs : ∀ t, q t ∈ regular := hp
  have hq : j z = q 0 := by change j z = J (p 0); rw [p.source,F.j_eq]
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨γ,⟨hg,he⟩,-⟩ := uniformization.regular_covering.existsUnique_continuousMap_lifts
    q (a₀ := 0) (e₀ := z) hq hs
  let r : C(unitInterval,ℂ) := ⟨F.x ∘ γ,F.continuous_x.comp γ.continuous⟩
  have hr : J ∘ r = q := funext fun t => (F.j_eq _).trans (congrFun he t)
  have h0 : r 0 = F.x z := congrArg F.x hg
  have eqp : r = p.toContinuousMap :=
    (regular_covering.existsUnique_continuousMap_lifts q (a₀ := 0) (e₀ := F.x z)
      ((F.j_eq z).trans hq) hs).unique ⟨h0,hr⟩ ⟨p.source,rfl⟩
  exact ⟨γ 1,(congrArg (fun f : C(unitInterval,ℂ) => f 1) eqp).trans p.target⟩

theorem transitive (F G : Sheet) : ∃ g : ModularMatrix, F.act g = G := by
  obtain ⟨z,hz⟩ := basepoint
  obtain ⟨w,hw⟩ := F.hits_regular (y := G.x z) (by rw [G.j_eq]; exact hz)
  have he : j z = j w := by rw [← G.j_eq, ← F.j_eq w, hw]
  obtain ⟨g,hg⟩ := (uniformization.coordinate_eq_iff_orbit z w).mp he
  exact ⟨g,ext_x hz ((congrArg F.x (show g • z = w from hg)).trans hw)⟩

theorem invariant_of_generators {α : Type*} (f : Sheet → α)
    (hR : ∀ i, f (rot i) = f i) (hM : ∀ i, f (mate i) = f i)
    (g : ModularMatrix) (F : Sheet) : f (F.act g) = f F := by
  have h : g ∈ Subgroup.closure ({ModularGroup.S,ModularGroup.T} : Set ModularMatrix) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  have hi (a : ModularMatrix) (ha : ∀ i, f (i.act a) = f i) (i : Sheet) :
      f (i.act a⁻¹) = f i := by
    rw [← ha (i.act a⁻¹),← act_mul,inv_mul_cancel,act_one]
  induction h using Subgroup.closure_induction generalizing F with
  | mem g hg =>
    rcases hg with rfl|ht
    · have he := hi modularTwo⁻¹ hM F
      rw [inv_inv] at he
      exact he
    · obtain rfl : g = ModularGroup.T := ht
      have he := hi ModularGroup.T⁻¹ (fun i => by rw [← turn,hR,hM]) F
      rwa [inv_inv] at he
  | one => rw [act_one]
  | mul x y _ _ hx hy => rw [act_mul,hy,hx]
  | inv x _ hx => exact hi x hx F

theorem connected {α : Type*} (f : Sheet → α)
    (hR : ∀ i, f (rot i) = f i) (hM : ∀ i, f (mate i) = f i)
    (F G : Sheet) : f F = f G := by
  obtain ⟨g,rfl⟩ := transitive G F
  exact invariant_of_generators f hR hM g G

end S3xS3.Analysis.Sheet

#print axioms S3xS3.Analysis.Sheet.rotations
#print axioms S3xS3.Analysis.Sheet.pairs
#print axioms S3xS3.Analysis.Sheet.turn
#print axioms S3xS3.Analysis.Sheet.transitive
#print axioms S3xS3.Analysis.Sheet.connected
