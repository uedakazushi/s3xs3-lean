module
public import DiscCylinder

/-! Logarithmic lifts of the six cusp cylinders and their fixed translations. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Six
local notation "W" => ℂ × ℂ
local notation "I" => unitInterval
variable (S : Six) {G : Type} [AddCommGroup G]

variable (i : Fin 6)

def good (R : Radius) : Prop :=
  R.r ≤ (S.disc i).r ∧ ∀ t, nome (width i) t ∈ R.disk → ∀ v,
    gauge i t (S.vector (mob (cuspFrame i) t) v) =
      periodHom t S.τ (S.localPeriod i (nome (width i) t)) (localBasis i *ᵥ v)

theorem exists_good : ∃ R, S.good i R := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (nome_small (width_pos i) (S.gauge_vector i))
  refine ⟨⟨min r (S.disc i).r,lt_min hr (S.disc i).pos⟩,min_le_right _ _,fun t ht ↦ ?_⟩
  exact h (lt_of_lt_of_le ht (min_le_left _ _)) t rfl

def rad : Radius := (S.exists_good i).choose

theorem rad_le : (S.rad i).r ≤ (S.disc i).r := (S.exists_good i).choose_spec.1

theorem rad_mem (q : (S.rad i).disk) : q.val ∈ Metric.ball 0 (S.disc i).r :=
  Metric.ball_subset_ball (S.rad_le i) q.property

def height : C((S.rad i).logs,ℂ) :=
  ⟨fun z ↦ width i * z.val,continuous_const.mul continuous_subtype_val⟩

theorem height_nome (z) : nome (width i) (S.height i z) = E z.val := by
  have hn : (width i : ℂ) ≠ 0 := by exact_mod_cast (width_pos i).ne'
  change Complex.exp (Sheet.kappa / (width i : ℂ) * ((width i : ℂ) * z.val)) = _
  unfold E
  congr 1
  field_simp

theorem height_mem (z) : nome (width i) (S.height i z) ∈ Metric.ball 0 (S.disc i).r := by
  rw [S.height_nome]
  exact S.rad_mem i ((S.rad i).q z)

theorem height_upper (z) : S.height i z ∈ U :=
  ((S.disc i).formula _ (S.height_mem i z)).1

theorem height_wind (z) : S.height i ((S.rad i).wind z) = S.height i z + width i :=
  (mul_add _ _ _).trans (congrArg (_ + ·) (mul_one _))

def above : C((S.rad i).logs,S.active) :=
  ⟨fun z ↦ ⟨cuspMark i (S.height i z),S.in_cusp i (S.height_mem i z)⟩,
    (((mob_analytic (cuspFrame i)).continuousOn.comp_continuous
      (S.height i).continuous (S.height_upper i)).subtype_mk _).subtype_mk _⟩

def cuspLift : C((S.rad i).Cylinder,S.Vectors) where
  toFun x := (S.above i x.1,ungauge i (S.height i x.1) x.2)
  continuous_toFun := by
    have ht := (S.height i).continuous.comp
      (continuous_fst : Continuous (Prod.fst : (S.rad i).Cylinder → _))
    have hb : Continuous (fun x : (S.rad i).Cylinder ↦ botRow (cuspFrame i) (S.height i x.1)) :=
      (continuous_const.mul ht).add continuous_const
    exact ((S.above i).continuous.comp continuous_fst).prodMk (continuous_snd.fst.prodMk
      ((continuous_snd.snd.add ((continuous_const.mul ht).mul continuous_snd.fst)).div
        hb (fun x ↦ botRow_ne _ (S.height_upper _ _))))

def cuspMap := S.marked.comp (S.cuspLift i)

theorem cuspMap_eq (x) :
    S.cuspMap i x = S.embed ((S.disc i).point (E x.1.val) x.2) := by
  rw [← S.height_nome i x.1,(S.disc i).point_nome (S.height_upper i x.1)]
  rfl

theorem cuspLift_turn (x) :
    S.cuspLift i ((S.rad i).turn x) = S.act (gen i) (S.cuspLift i x) := by
  let t := S.height i x.1
  have ht := S.height_upper i x.1
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
  · change mob (cuspFrame i) (S.height i ((S.rad i).wind x.1)) =
      mob (generator i) (mob (cuspFrame i) t)
    rw [S.height_wind]
    exact (frame_period i ht).1.symm
  · change ungauge i (S.height i ((S.rad i).wind x.1)) x.2 =
      S.fibreMap (gen i) (mob (cuspFrame i) t) (ungauge i t x.2)
    unfold gen
    rw [S.height_wind,S.fibreMap_generator]
    have h := gauge_period i ht (ungauge i t x.2)
    rw [gauge_right _ ht] at h
    have ht' : t + width i ∈ U := by rw [← S.height_wind]; exact S.height_upper i _
    exact (congrArg (ungauge i (t+width i)) h.symm).trans (gauge_left i ht' _)

theorem cuspMap_turn (x) : S.cuspMap i ((S.rad i).turn x) = S.cuspMap i x := by
  rw [cuspMap, ContinuousMap.comp_apply, S.cuspLift_turn,S.marked_act]
  rfl


set_option maxHeartbeats 1000000 in
theorem second_row : ∀ j, localBasis j 1 = d j := by
  intro j
  funext k
  fin_cases j <;> fin_cases k <;> decide +kernel

def fixedPeriod (v : Vec 4) : C((S.rad i).disk,W) where
  toFun q := periodHom 0 S.τ (S.localPeriod i q.val) (localBasis i *ᵥ v)
  continuous_toFun := by
    have hh : Continuous (fun q : (S.rad i).disk ↦ S.localPeriod i q.val) :=
      continuous_iff_continuousAt.mpr fun q ↦
        ((S.disc i).hol _ (S.rad_mem i q)).2.2.2.2.continuousAt.comp continuous_subtype_val.continuousAt
    exact continuous_const.prodMk (continuous_const.add (continuous_const.mul hh))

theorem fixed_gauge (v : Vec 4) (hv : d i ⬝ᵥ v = 0) (z) :
    gauge i (S.height i z) (S.vector (S.above i z).val.val v) =
      S.fixedPeriod i v ((S.rad i).q z) := by
  have hq : nome (width i) (S.height i z) ∈ (S.rad i).disk := by
    rw [S.height_nome]
    exact z.property
  have h := (S.exists_good i).choose_spec.2 _ hq v
  rw [S.height_nome] at h
  have h₁ : (localBasis i *ᵥ v) 1 = 0 := by
    change localBasis i 1 ⬝ᵥ v = 0
    rw [second_row,hv]
  refine h.trans ?_
  change periodHom _ _ _ _ = periodHom 0 S.τ (S.localPeriod i (E z.val)) (localBasis i *ᵥ v)
  simp [periodHom,period,h₁]

theorem cuspLift_vert (v : Vec 4) (hv : d i ⬝ᵥ v = 0) (x) :
    S.cuspLift i ((S.rad i).vert (S.fixedPeriod i v) x) =
      S.advance v (S.cuspLift i x) := by
  let t := S.height i x.1
  let w := S.vector (S.above i x.1).val.val v
  refine Prod.ext rfl ?_
  change ungauge i t (x.2 + S.fixedPeriod i v ((S.rad i).q x.1)) =
    ungauge i t x.2 + w
  rw [← S.fixed_gauge i v hv]
  have ha : ungauge i t (x.2 + gauge i t w) =
      ungauge i t x.2 + ungauge i t (gauge i t w) := by
    apply Prod.ext <;> simp [ungauge]
    ring
  exact ha.trans (congrArg (ungauge i t x.2 + ·) (gauge_left _ (S.height_upper _ _) _))

theorem cuspMap_vert (v : Vec 4) (hv : d i ⬝ᵥ v = 0) (x) :
    S.cuspMap i ((S.rad i).vert (S.fixedPeriod i v) x) = S.cuspMap i x := by
  rw [cuspMap,ContinuousMap.comp_apply,S.cuspLift_vert _ _ hv,S.marked_advance]
  rfl

theorem atHeight (z : (S.rad i).logs) : ∃ f : C(W,(S.rad i).Cylinder),
    (∀ w, S.cuspLift i (f w) = S.markAt (S.above i z) w) ∧
    ∀ v : Vec 4, d i ⬝ᵥ v = 0 → ∀ w, f (S.translation (S.above i z) v w) =
      (S.rad i).vert (S.fixedPeriod i v) (f w) := by
  let t := S.height i z
  let f : C(W,(S.rad i).Cylinder) :=
    ⟨fun w ↦ (z,gauge i t w),continuous_const.prodMk (continuous_fst.prodMk
      ((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)))⟩
  refine ⟨f,fun w ↦ Prod.ext rfl (gauge_left _ (S.height_upper _ _) w),?_⟩
  intro v hv w
  refine Prod.ext rfl ?_
  change gauge i t (w + S.vector (S.above i z).val.val v) =
    gauge i t w + S.fixedPeriod i v ((S.rad i).q z)
  rw [← S.fixed_gauge _ _ hv]
  unfold t
  apply Prod.ext <;> simp [gauge]
  ring

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.cuspLift_turn
#print axioms S3xS3.Analysis.Six.cuspLift_vert
#print axioms S3xS3.Analysis.Six.cuspMap_vert
#print axioms S3xS3.Analysis.Six.atHeight
