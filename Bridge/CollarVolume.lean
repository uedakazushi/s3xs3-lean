module
public import Collar
public import S3xS3.ChartChange

/-! Transferring the volume across the exponential and the cusp gauge. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

theorem tri_jac {g u k l v : ℂ → ℂ} {x : ComplexModel}
    (hg : AnalyticAt ℂ g (x 0)) (hu : AnalyticAt ℂ u (x 0))
    (hk : AnalyticAt ℂ k (x 0)) (hl : AnalyticAt ℂ l (x 0)) (hv : AnalyticAt ℂ v (x 0)) :
    jac (tri g u k l v) x = deriv g (x 0) * k (x 0) :=
  triangular_det (tri_at _ _ _ _ _ _) ((tri_hol hg hu hk hl hv).differentiableAt (by simp))
    hg.differentiableAt hu.differentiableAt hk.differentiableAt hl.differentiableAt hv.differentiableAt

def reparam (f : ℂ → ℂ) (x : ComplexModel) := triple (f (x 0)) (x 1) (x 2)

theorem reparam_hol {x : ComplexModel} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (x 0)) :
    ContDiffAt ℂ ω (reparam f) x :=
  triple_hol (hf.contDiffAt.comp x (ev_hol 0 x)) (ev_hol 1 x) (ev_hol 2 x)

theorem reparam_jac {x : ComplexModel} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (x 0)) :
    jac (reparam f) x = deriv f (x 0) := by
  have he : reparam f = tri f (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
    ext y i
    simp [reparam,tri]
  rw [he,tri_jac hf analyticAt_const analyticAt_const analyticAt_const analyticAt_const,mul_one]

def frameMap (j : Fin 6) :=
  tri (mob (cuspFrame j)) (fun _ => 0) (fun z => 1 / botRow (cuspFrame j) z)
    (fun z => d j 2 * z / botRow (cuspFrame j) z) (fun _ => 0)

theorem frameMap_fibre (j) (x : ComplexModel) :
    (frameMap j x 1,frameMap j x 2) = ungauge j (x 0) (x 1,x 2) := by
  simp [frameMap,tri,ungauge]
  ring

theorem frameMap_mem (j) (x : ComplexModel) : frameMap j x ∈ tube U := mob_maps _ _

theorem frameMap_hol (j) {x} (hx : x ∈ tube U) :
    ContDiffAt ℂ ω (frameMap j) x := by
  have hn := botRow_ne (cuspFrame j) hx
  have hb := botRow_analytic (cuspFrame j) (x 0)
  exact tri_hol (mob_analytic _ _ hx) analyticAt_const (analyticAt_const.div hb hn)
    ((analyticAt_const.mul analyticAt_id).div hb hn) analyticAt_const

theorem frameMap_jac (j) {x} (hx : x ∈ tube U) :
    jac (frameMap j) x = 1 / botRow (cuspFrame j) (x 0) ^ 3 := by
  have hn := botRow_ne (cuspFrame j) hx
  have hb := botRow_analytic (cuspFrame j) (x 0)
  have h : jac (frameMap j) x = deriv (mob (cuspFrame j)) (x 0) *
      (1 / botRow (cuspFrame j) (x 0)) :=
    tri_jac (mob_analytic _ _ hx) analyticAt_const (analyticAt_const.div hb hn)
      ((analyticAt_const.mul analyticAt_id).div hb hn) analyticAt_const
  rw [h,(mob_deriv _ hx).deriv]
  field_simp

namespace Six
variable (S : Six)

def Fits (F : ComplexModel → S.Regular) (a : ComplexModel → ℂ) (x : ComplexModel) : Prop :=
  ∃ y ∈ tube U, Change F S.uniform a S.dens x y

namespace Fits
variable {S} {F G : ComplexModel → S.Regular} {a b : ComplexModel → ℂ} {x y : ComplexModel}

theorem pre (h : S.Fits G b y) (hg : Change F G a b x y) : S.Fits F a x := by
  obtain ⟨z,hz,h'⟩ := h
  exact ⟨z,hz,hg.trans h'⟩

theorem change (h : S.Fits F a x) (h' : S.Fits G b y) (hn : b y ≠ 0)
    (he : F x = G y) : Change F G a b x y := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨w,hw,hw'⟩ := h'
  exact (hz'.trans (S.uniform_change hz hw (hz'.eq.symm.trans (he.trans hw'.eq)))).trans
    (hw'.symm hn)

theorem local_map (h : S.Fits F a x) (hn : a x ≠ 0) : IsLocalHomeomorphOn F {x} := by
  obtain ⟨z,hz,hz'⟩ := h
  exact hz'.local_map hn (local_singleton S.uniform_local hz)

end Fits

theorem fits_uniform {x} (hx : x ∈ tube U) : S.Fits S.uniform S.dens x :=
  ⟨x,hx,Change.refl _ _ _⟩

def logarithmic (j : Fin 6) (x : ComplexModel) := S.collar j (x 0) (x 1,x 2)
def logDens (j : Fin 6) (x : ComplexModel) := slash S.f (cuspFrame j) (x 0)

theorem fits_logarithmic (j) {x} (hx : x ∈ tube U) :
    S.Fits (S.logarithmic j) (S.logDens j) x := by
  refine ⟨_,frameMap_mem j x,frameMap j,rfl,frameMap_hol j hx,?_,?_⟩
  · apply Eventually.of_forall
    intro y
    rw [Function.comp_apply,S.uniform_apply (frameMap_mem j y),frameMap_fibre]
    rfl
  · rw [frameMap_jac _ hx]
    change _ / _ ^ 3 = S.f (mob (cuspFrame j) (x 0)) * _
    rw [← div_eq_mul_one_div]

namespace Disc
variable {S} {j : Fin 6} (D : S.Disc j)

def param (x : ComplexModel) := D.point (x 0) (x 1,x 2)
def coeff (x : ComplexModel) := D.u (x 0)

theorem log_change {x : ComplexModel} (h : nome (width j) (x 0) ∈ Metric.ball 0 D.r) :
    Change (S.logarithmic j) D.param (S.logDens j) D.coeff x (reparam (nome (width j)) x) := by
  have ht := (D.formula _ h).1
  refine ⟨_,rfl,reparam_hol (nome_analytic _ _),?_,?_⟩
  · filter_upwards [(tube_open isOpen_upperHalfPlaneSet).eventually_mem (show x ∈ tube U from ht)]
      with y hy
    exact (D.point_nome hy (y 1,y 2)).symm
  · rw [reparam_jac (nome_analytic _ _)]
    exact (D.formula _ h).2.2.2

theorem fits {x : ComplexModel} (h : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0) :
    S.Fits D.param D.coeff x := by
  let y := triple (liftNome (width j) (x 0)) (x 1) (x 2)
  have he : nome (width j) (y 0) = x 0 := nome_lift (width_pos j) hn
  have hh : nome (width j) (y 0) ∈ Metric.ball 0 D.r := by rwa [he]
  have ht := (D.formula _ hh).1
  have hg := D.log_change hh
  rw [show reparam (nome (width j)) y = x by rw [reparam,he]; exact triple_e x] at hg
  apply (S.fits_logarithmic j (show y ∈ tube U from ht)).pre
  exact hg.symm (div_ne_zero (S.R.ne _ (mob_maps _ _)) (pow_ne_zero _ (botRow_ne _ ht)))

end Disc
end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.Fits.change
#print axioms S3xS3.Analysis.Six.Fits.local_map
#print axioms S3xS3.Analysis.Six.fits_logarithmic
#print axioms S3xS3.Analysis.Six.Disc.fits
