module
public import EndStrata

/-! Common real period maps and transverse coordinates for the two types of nodal fibre. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet


open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap
namespace Stratum
local notation "W" => ℂ × ℂ
variable {X : Type}

def line (d : ℝ) (u : ℂ) : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun a := a 0 * (d:ℂ) + a 1 * u
  map_add' a b := by simp only [Pi.add_apply,Complex.ofReal_add]; ring
  map_smul' t a := by
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,Complex.real_smul]
    ring

def plane (d : ℝ) (u v : ℂ) : (Fin 3 → ℝ) →ₗ[ℝ] W where
  toFun a := (a 0 * (d:ℂ) + a 1 * u,a 2 + a 1 * v)
  map_add' a b := by
    simp only [Pi.add_apply,Complex.ofReal_add,Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> ring
  map_smul' t a := by
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Prod.smul_mk,Complex.real_smul,Prod.mk.injEq]
    constructor <;> ring

private theorem independent {d : ℝ} {u : ℂ} (hd : d ≠ 0) (hu : u.im ≠ 0)
    {a c : ℝ} (h : (a : ℂ)*d+c*u = 0) : a = 0 ∧ c = 0 := by
  have hc : c = 0 := by simpa [hu] using congrArg Complex.im h
  exact ⟨by simpa [hc,hd] using h,hc⟩

theorem periodic_line {b : ℂ → X} {d : ℝ} {u : ℂ} (hd : d ≠ 0) (hu : u.im ≠ 0)
    (h : ∀ x y, b x = b y ↔ ∃ m n : ℤ, y-x = m*(d:ℂ) + n*u) : Periodic b := by
  refine ⟨2,line d u,by decide,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro a ha
    obtain ⟨h₀,h₁⟩ := independent hd hu (a := a 0) (c := a 1) ha
    funext i
    fin_cases i <;> simp [h₀,h₁]
  · intro x y
    rw [h]
    change _ ↔ ∃ a : Fin 2 → ℤ, y-x = ((a 0 : ℝ) : ℂ)*d+((a 1 : ℝ) : ℂ)*u
    simp only [Complex.ofReal_intCast]
    exact ⟨fun ⟨m,n,he⟩ ↦ ⟨![m,n],he⟩,fun ⟨a,he⟩ ↦ ⟨a 0,a 1,he⟩⟩

theorem periodic_plane {b : W → X} {d : ℝ} {u : ℂ} (hd : d ≠ 0) (hu : u.im ≠ 0)
    (v : ℂ) (h : ∀ x y, b x = b y ↔ ∃ m n l : ℤ,
      y.1-x.1 = m*(d:ℂ)+n*u ∧ y.2-x.2 = l+n*v) : Periodic b := by
  refine ⟨3,plane d u v,by decide,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro a ha
    obtain ⟨h₀,h₁⟩ := independent hd hu (a := a 0) (c := a 1) (congrArg Prod.fst ha)
    have h₂ : a 2 = 0 := by simpa [plane,h₁] using congrArg Prod.snd ha
    funext i
    fin_cases i <;> simp [h₀,h₁,h₂]
  · intro x y
    rw [h]
    change _ ↔ ∃ a : Fin 3 → ℤ, y-x = (((a 0 : ℝ) : ℂ)*d+((a 1 : ℝ) : ℂ)*u,
      ((a 2 : ℝ) : ℂ)+((a 1 : ℝ) : ℂ)*v)
    simp only [Complex.ofReal_intCast,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
    exact ⟨fun ⟨m,n,l,he⟩ ↦ ⟨![m,n,l],he⟩,fun ⟨a,he⟩ ↦ ⟨a 0,a 1,a 2,he⟩⟩

def axis (p : W × ℂ) := triple (E p.1.2) (p.2/E p.1.2) p.1.1

@[simp] theorem node_axis (p) : node (axis p) = p.2 := by
  simp [axis,node,mul_div_cancel₀ _ (E_ne _)]

theorem exp_local : IsLocalHomeomorph expLast := by
  intro x
  exact jac_local (expLast_hol x)
    (by rw [expLast_jac]; exact mul_ne_zero Sheet.kappa_ne (E_ne _)) _ rfl

theorem axis_local : IsLocalHomeomorph axis := by
  have hc : Continuous axis := by
    have h := E_cont.comp (continuous_snd.comp (continuous_fst (X := W) (Y := ℂ)))
    exact triple_cont h (continuous_snd.div h fun _ ↦ E_ne _) (continuous_fst.comp continuous_fst)
  have he : nodeMap ∘ axis = expLast ∘ tripleHomeo ∘ (Homeomorph.prodComm W ℂ) := by
    funext p
    simp only [Function.comp_apply,nodeMap,node_axis]
    rfl
  have hl : IsLocalHomeomorph (nodeMap ∘ axis) := he ▸ exp_local.comp
    (tripleHomeo.isLocalHomeomorph.comp (Homeomorph.prodComm W ℂ).isLocalHomeomorph)
  refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hl.isLocalHomeomorphOn.of_comp_left ?_ (fun _ _ ↦ hc.continuousAt))
  rintro _ ⟨p,_,rfl⟩
  exact jac_local (nodeMap_hol _) (by rw [nodeMap_jac]; exact E_ne _) _ rfl

def cross (p : ℂ × W) := triple p.2.1 p.2.2 p.1

theorem cross_local : IsLocalHomeomorph cross :=
  tripleHomeo.isLocalHomeomorph.comp ((Homeomorph.prodAssoc ℂ ℂ ℂ).isLocalHomeomorph.comp
    (Homeomorph.prodComm ℂ W).isLocalHomeomorph)

/-- In the second logarithm subtract the first one, to remove the diagonal phase. -/
def slope : W ≃ₜ W where
  toFun p := (p.1+p.2,p.1)
  invFun p := (p.2,p.1-p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (continuous_fst.sub continuous_snd)

def wideAxis (p : W × ℂ) := expLast (axis (slope p.1,p.2))

theorem wideAxis_local : IsLocalHomeomorph wideAxis :=
  exp_local.comp (axis_local.comp (slope.prodCongr (Homeomorph.refl ℂ)).isLocalHomeomorph)

@[simp] theorem node_wideAxis (p) : node (wideAxis p) = p.2 :=
  node_axis (slope p.1,p.2)

end Stratum

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Stratum.periodic_line
#print axioms S3xS3.Analysis.Stratum.periodic_plane
#print axioms S3xS3.Analysis.Stratum.axis_local
#print axioms S3xS3.Analysis.Stratum.cross_local
#print axioms S3xS3.Analysis.Stratum.wideAxis_local
