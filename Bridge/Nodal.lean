module
public import NodeCoordinates

/-! The nodal chart. On its dense torus part compute the volume and every identification. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

def expLast (x : ComplexModel) := triple (x 0) (x 1) (E (x 2))

theorem expLast_hol (x) : ContDiffAt ℂ ω expLast x :=
  triple_hol (ev_hol 0 x) (ev_hol 1 x) ((E_hol _).contDiffAt.comp x (ev_hol 2 x))

theorem expLast_jac (x) : jac expLast x = Sheet.kappa * E (x 2) := by
  have he : expLast = vertical id E 1 0 0 1 := by
    funext y
    simp [expLast,vertical]
  rw [he,vertical_jac _ _ _ _ _ _ _ analyticAt_id (E_hol _)]
  simp [E_deriv]

theorem period_mul_iff (t τ v z w a b : ℂ) :
    -(z,w) + (a,b) ∈ lattice t τ v ↔
      ∃ m n l : ℤ, a = z + (m+n*τ) ∧ E b = E (n*v) * E t ^ l * E w := by
  rw [mem_lattice]
  constructor
  · rintro ⟨i,j,m,n,h⟩
    obtain ⟨h₁,h₂⟩ : (m : ℂ) + n*τ = -z+a ∧ (i : ℂ) - t*j + n*v = -w+b :=
      Prod.mk.inj h
    refine ⟨m,n,-j,by linear_combination -h₁,?_⟩
    rw [← E_zsmul,← E_add,← E_add,E_eq]
    refine ⟨i,?_⟩
    push_cast
    linear_combination -h₂
  · rintro ⟨m,n,l,ha,hb⟩
    rw [← E_zsmul,← E_add,← E_add,E_eq] at hb
    obtain ⟨i,hi⟩ := hb
    refine ⟨i,-l,m,n,Prod.ext ?_ ?_⟩
    · change (m : ℂ) + n*τ = -z+a
      rw [ha,neg_add_cancel_left]
    · change (i : ℂ) - t*↑(-l) + n*v = -w+b
      push_cast
      linear_combination -hi

namespace Six.Disc
variable {S : Six} {j : Fin 6} (D : S.Disc j)

/-- The two multiplicative variables are the nome and the last fibre variable. -/
def cylinder (x : ComplexModel) := D.point (x 0) (x 1,Analysis.L (x 2))
def cylCoeff (x : ComplexModel) := (D.u (x 0) / Sheet.kappa) / x 2

theorem exp_change {x : ComplexModel} (hq : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0) :
    Change D.param D.cylinder D.coeff D.cylCoeff x (expLast x) := by
  refine ⟨expLast,rfl,expLast_hol x,?_,?_⟩
  · have ho : IsOpen (tube (Metric.ball 0 D.r)) := tube_open Metric.isOpen_ball
    filter_upwards [ho.eventually_mem (show x ∈ tube (Metric.ball 0 D.r) from hq),(ev_cont 0).continuousAt.eventually_ne hn] with y hy hn'
    apply (D.point_eq hy hn' hy hn' _ _).mpr
    rw [period_mul_iff]
    exact ⟨rfl,0,0,0,by simp [expLast],by simp [expLast,E_L (E_ne _)]⟩
  · rw [expLast_jac]
    simp only [cylCoeff,coeff,expLast,triple₀,triple₂]
    have hκ := Sheet.kappa_ne
    have hE := E_ne (x 2)
    field_simp

theorem cyl_fits {x : ComplexModel} (hq : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0)
    (hx : x 2 ≠ 0) : S.Fits D.cylinder D.cylCoeff x := by
  let y := triple (x 0) (x 1) (Analysis.L (x 2))
  have h := D.exp_change (x := y) hq hn
  rw [show expLast y = x by simp [expLast,y,E_L hx]] at h
  exact (D.fits (x := y) hq hn).pre (h.symm (D.hol _ hq).2.2.2.1)

def simple (x : ComplexModel) := D.point (node x) (x 2,Analysis.L (x 0))
def simpleCoeff (x : ComplexModel) := D.u (node x) / Sheet.kappa

theorem node_change {x} (h : node x ≠ 0) :
    Change D.simple D.cylinder D.simpleCoeff D.cylCoeff x (nodeMap x) := by
  refine ⟨nodeMap,rfl,nodeMap_hol x,EventuallyEq.rfl,?_⟩
  rw [nodeMap_jac]
  exact (div_mul_cancel₀ _ (node_ne h).1).symm

theorem simple_fits {x} (hq : node x ∈ Metric.ball 0 D.r) (hn : node x ≠ 0) :
    S.Fits D.simple D.simpleCoeff x :=
  (D.cyl_fits (x := nodeMap x) hq hn (node_ne hn).1).pre (D.node_change hn)

def nodal : Patch S.Regular where
  domain := node ⁻¹' Metric.ball 0 D.r
  live := {x | node x ≠ 0}
  param := D.simple
  coeff := D.simpleCoeff
  isOpen := Metric.isOpen_ball.preimage node_cont
  live_open := isOpen_ne_fun node_cont continuous_const
  dense x _ := node_frequently x
  hol x h := (((D.hol _ h).2.2.1.contDiffAt.comp x (node_hol x)).div_const _)
  unit _ h := div_ne_zero (D.hol _ h).2.2.2.1 Sheet.kappa_ne

def multiplier (n : ℤ) (q : ℂ) := E (n * S.localPeriod j q)

theorem simple_eq (hn : width j = 1) {x y}
    (hx : node x ∈ Metric.ball 0 D.r) (hy : node y ∈ Metric.ball 0 D.r)
    (hx' : node x ≠ 0) (hy' : node y ≠ 0) :
    D.simple x = D.simple y ↔ node x = node y ∧
      ∃ m n l : ℤ, y 2 = x 2 + (m+n*S.τ) ∧
        y 0 = multiplier (S := S) (j := j) n (node x) * node x ^ l * x 0 := by
  rw [simple,simple,D.point_eq hx hx' hy hy',period_mul_iff,E_L (node_ne hx').1,
    E_L (node_ne hy').1,hn]
  rw [show E (liftNome 1 (node x)) = node x from E_L hx']
  rfl


theorem nodal_live_compat : D.nodal.RegularOverlap D.nodal := by
  intro x hx y hy h
  have hf := D.simple_fits hx h.1
  have hg := D.simple_fits hy h.2.1
  have hn := D.nodal.unit y hy
  exact ⟨hf.change hg hn h.2.2,hg.local_map hn⟩

theorem nodal_param (x : ComplexModel) : D.nodal.param x = D.simple x := rfl

theorem nodal_base {x : ComplexModel} (hx : x ∈ D.nodal.domain) (hn : x ∈ D.nodal.live) :
    S.baseT (D.simple x) = D.φ (node x) ∧ S.baseX (D.simple x) ≠ 0 :=
  D.point_base hx hn _

theorem nodal_same {x y} (hx : x ∈ D.nodal.domain) (hy : y ∈ D.nodal.domain)
    (h : D.nodal.Meets D.nodal x y) : node x = node y := by
  refine tendsto_nhds_unique_of_frequently_eq (node_cont.continuousAt.comp
    (continuous_fst.continuousAt (x := (x,y)))).tendsto
    (node_cont.continuousAt.comp continuous_snd.continuousAt).tendsto (h.mp ?_)
  filter_upwards [((D.nodal.isOpen).prod (D.nodal.isOpen)).eventually_mem
    (show (x,y) ∈ D.nodal.domain ×ˢ D.nodal.domain from ⟨hx,hy⟩)] with p hp ho
  exact ((D.point_eq hp.1 ho.1 hp.2 ho.2.1 _ _).mp ho.2.2).1

end Six.Disc

end S3xS3.Analysis

#print axioms S3xS3.Analysis.period_mul_iff
#print axioms S3xS3.Analysis.Six.Disc.simple_fits
#print axioms S3xS3.Analysis.Six.Disc.simple_eq
#print axioms S3xS3.Analysis.Six.Disc.nodal_same
