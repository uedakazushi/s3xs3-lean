module
public import Regular
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import S3xS3.Presentation

/-! Holomorphic volume and actual coordinates on the regular quotient. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open scoped ContDiff
open Decagon Decagon.Period

def triple (t z w : ℂ) : ComplexModel := WithLp.toLp 2 ![t,z,w]

@[simp] theorem triple₀ (t z w) : triple t z w 0 = t := rfl
@[simp] theorem triple₁ (t z w) : triple t z w 1 = z := rfl
@[simp] theorem triple₂ (t z w) : triple t z w 2 = w := rfl

@[simp] theorem triple_e (x : ComplexModel) : triple (x 0) (x 1) (x 2) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem triple_ext {x y : ComplexModel} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1)
    (h₂ : x 2 = y 2) : x = y := by
  rw [← triple_e x,h₀,h₁,h₂,triple_e]

theorem triple_hol {t z w : ComplexModel → ℂ} {x}
    (ht : ContDiffAt ℂ ω t x) (hz : ContDiffAt ℂ ω z x) (hw : ContDiffAt ℂ ω w x) :
    ContDiffAt ℂ ω (fun p => triple (t p) (z p) (w p)) x := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ht
  · exact hz
  · exact hw

theorem ev_hol (i : Fin 3) (x : ComplexModel) :
    ContDiffAt ℂ ω (fun p : ComplexModel => p i) x :=
  (PiLp.proj 2 _ i : ComplexModel →L[ℂ] ℂ).contDiff.contDiffAt

theorem ev_cont (i : Fin 3) : Continuous (fun p : ComplexModel => p i) :=
  (PiLp.proj 2 _ i : ComplexModel →L[ℂ] ℂ).continuous

def tri (g u k l v : ℂ → ℂ) (x : ComplexModel) : ComplexModel :=
  triple (g (x 0)) (x 1 + u (x 0)) (k (x 0) * x 2 + l (x 0) * x 1 + v (x 0))

theorem tri_hol {g u k l v : ℂ → ℂ} {x : ComplexModel}
    (hg : AnalyticAt ℂ g (x 0)) (hu : AnalyticAt ℂ u (x 0))
    (hk : AnalyticAt ℂ k (x 0)) (hl : AnalyticAt ℂ l (x 0)) (hv : AnalyticAt ℂ v (x 0)) :
    ContDiffAt ℂ ω (tri g u k l v) x :=
  triple_hol (hg.contDiffAt.comp x (ev_hol 0 x))
    ((ev_hol 1 x).add (hu.contDiffAt.comp x (ev_hol 0 x)))
    ((((hk.contDiffAt.comp x (ev_hol 0 x)).mul (ev_hol 2 x)).add
      ((hl.contDiffAt.comp x (ev_hol 0 x)).mul (ev_hol 1 x))).add
      (hv.contDiffAt.comp x (ev_hol 0 x)))

theorem tri_at (g u k l v : ℂ → ℂ) (x) : TriangularAt (tri g u k l v) x g u k l v :=
  Eventually.of_forall fun _ => ⟨rfl,rfl,rfl⟩

def tube (D : Set ℂ) : Set ComplexModel := {x | x 0 ∈ D}

theorem tube_open {D : Set ℂ} (hD : IsOpen D) : IsOpen (tube D) := hD.preimage (ev_cont 0)

def splitHomeo (D : Set ℂ) : (tube D) ≃ₜ D × (ℂ × ℂ) where
  toFun x := (⟨x.val 0,x.property⟩,x.val 1,x.val 2)
  invFun p := ⟨triple p.1 p.2.1 p.2.2,p.1.property⟩
  left_inv x := Subtype.ext (triple_e _)
  right_inv _ := rfl
  continuous_toFun := ((ev_cont 0 |>.comp continuous_subtype_val).subtype_mk _).prodMk
    (((ev_cont 1).comp continuous_subtype_val).prodMk ((ev_cont 2).comp continuous_subtype_val))
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd)).subtype_mk _

namespace Six
variable (S : Six)

def uniform (x : ComplexModel) : S.Regular :=
  S.raw (halfPlane (ofComplex (x 0))) (x 1,x 2)

theorem uniform_apply {x : ComplexModel} (h : x ∈ tube U) :
    S.uniform x = S.raw ⟨x 0,h⟩ (x 1,x 2) := by
  unfold uniform
  exact congrArg (fun z => S.raw z (x 1,x 2)) (Subtype.ext (coe_of_mem h))

theorem uniform_local : IsLocalHomeomorphOn S.uniform (tube U) := by
  apply local_of_restrict (tube_open isOpen_upperHalfPlaneSet)
  have he : (fun x : tube U => S.uniform x) =
      (fun p : U × (ℂ × ℂ) => S.raw p.1 p.2) ∘ splitHomeo U :=
    funext fun x => S.uniform_apply x.property
  rw [he]
  exact S.raw_local.comp (splitHomeo U).isLocalHomeomorph

theorem uniform_surj (y : S.Regular) : ∃ x ∈ tube U, S.uniform x = y := by
  obtain ⟨z,⟨a,b⟩,rfl⟩ := S.raw_surj y
  have h : triple z.val a b ∈ tube U := z.property
  exact ⟨_,h,S.uniform_apply h⟩


def dens (x : ComplexModel) := S.f (x 0)

def movePoint (g : Γ) (v : Vec 4) :=
  tri (mob g.val) (fun _ => v 2 + v 3 * S.τ)
    (fun z => 1 / botRow g.val z) (S.twist g)
    (fun z => v 0 - mob g.val z * v 1 + v 3 * S.σ (mob g.val z))

theorem move_base (g v x) : S.movePoint g v x 0 = mob g.val (x 0) := rfl

theorem move_fibre (g v x) :
    (S.movePoint g v x 1,S.movePoint g v x 2) =
      S.fibreMap g (x 0) (x 1,x 2) + S.vector (mob g.val (x 0)) v := by
  refine Prod.ext rfl ?_
  simp [movePoint,tri,fibreMap,shear,vector,periodHom,period]
  ring

theorem move_mem (g v x) : S.movePoint g v x ∈ tube U := mob_maps _ _

theorem move_uniform (g v) {x} (hx : x ∈ tube U) :
    S.uniform (S.movePoint g v x) = S.uniform x := by
  rw [S.uniform_apply hx,S.uniform_apply (S.move_mem _ _ _),S.move_fibre]
  apply (S.raw_eq _ _ _ _).mpr
  refine ⟨g,rfl,?_⟩
  change -S.fibreMap g (x 0) (x 1,x 2) +
    (S.fibreMap g (x 0) (x 1,x 2) + S.vector (mob g.val (x 0)) v) ∈ _
  rw [neg_add_cancel_left]
  exact ⟨v,rfl⟩

theorem exists_move {x y} (hx : x ∈ tube U) (hy : y ∈ tube U)
    (he : S.uniform x = S.uniform y) : ∃ g v, S.movePoint g v x = y := by
  rw [S.uniform_apply hx,S.uniform_apply hy] at he
  obtain ⟨g,hg,hv⟩ := (S.raw_eq _ _ _ _).mp he.symm
  have h : mob g.val (x 0) = y 0 := congrArg Subtype.val hg
  obtain ⟨v,hd⟩ := hv
  refine ⟨g,v,triple_ext h ?_ ?_⟩
  all_goals
    have H := S.move_fibre g v x
    rw [h] at H
    change S.vector (y 0) v = -S.fibreMap g (x 0) (x 1,x 2) + (y 1,y 2) at hd
    rw [hd,add_neg_cancel_left] at H
  · exact congrArg Prod.fst H
  · exact congrArg Prod.snd H

theorem move_hol (g v) {x} (hx : x ∈ tube U) :
    ContDiffAt ℂ ω (S.movePoint g v) x := by
  have hg := mob_analytic g.val _ hx
  have hs := (S.σ_analytic _ (mob_maps _ _)).comp hg
  exact tri_hol hg analyticAt_const
    (analyticAt_const.div (botRow_analytic g.val _) (botRow_ne _ hx))
    (S.twist_analytic g _ hx)
    ((analyticAt_const.sub (hg.mul analyticAt_const)).add (analyticAt_const.mul hs))

theorem move_volume (g v) {x} (hx : x ∈ tube U) :
    S.dens x = S.dens (S.movePoint g v x) * jac (S.movePoint g v) x := by
  have hg := mob_analytic g.val _ hx
  have hs := (S.σ_analytic _ (mob_maps _ _)).comp hg
  have hk : AnalyticAt ℂ (fun z => 1 / botRow g.val z) (x 0) :=
    analyticAt_const.div (botRow_analytic _ _) (botRow_ne _ hx)
  have hv : AnalyticAt ℂ (fun z => v 0 - mob g.val z * v 1 + v 3 * S.σ (mob g.val z)) (x 0) :=
    (analyticAt_const.sub (hg.mul analyticAt_const)).add (analyticAt_const.mul hs)
  exact regular_volume (G := S.movePoint g v) (f := S.f) (tri_at _ _ _ _ _ x)
    ((S.move_hol g v hx).differentiableAt (by simp)) (mob_deriv _ hx)
    (differentiableAt_const _) hk.differentiableAt (S.twist_analytic g _ hx).differentiableAt
    hv.differentiableAt (botRow_ne _ hx) rfl (S.R.weight g.property _ hx)

theorem uniform_change {x y} (hx : x ∈ tube U) (hy : y ∈ tube U)
    (he : S.uniform x = S.uniform y) : Change S.uniform S.uniform S.dens S.dens x y := by
  obtain ⟨g,v,rfl⟩ := S.exists_move hx hy he
  refine ⟨S.movePoint g v,rfl,S.move_hol g v hx,?_,S.move_volume _ _ hx⟩
  exact ((tube_open isOpen_upperHalfPlaneSet).eventually_mem hx).mono
    fun z hz => (S.move_uniform g v hz).symm

def regularAtlas : Presentation Unit S.Regular where
  domain _ := tube U
  param _ := S.uniform
  coeff _ := S.dens
  isOpen _ := tube_open isOpen_upperHalfPlaneSet
  local_map _ := S.uniform_local
  cover x := ⟨(),S.uniform_surj x⟩
  hol _ x hx := (S.R.hol _ hx).contDiffAt.comp x (ev_hol 0 x)
  unit _ _ hx := S.R.ne _ hx
  compatible _ _ _ hx _ hy := S.uniform_change hx hy

theorem regular_volume_atlas :
    ∃ (_ : ChartedSpace ComplexModel S.Regular) (_ : IsManifold S3xS3.I ω S.Regular),
      HasTrivialCanonicalBundle S.Regular := S.regularAtlas.exists_atlas

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.uniform_local
#print axioms S3xS3.Analysis.Six.move_volume
#print axioms S3xS3.Analysis.Six.regular_volume_atlas
