module
public import Normalized

/-! An integral splitting at all six ends. In the local basis the extension
parameter is holomorphic all the way to the centre. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix

def localBasis (j : Fin 6) : Mat 4 4 :=
  let g := (cuspFrame j).val
  !![g 1 1, -g 0 1, 0, 0; -g 1 0, g 0 0, d j 2, d j 3;
    0,0,1,0; 0,0,0,1]

def globalBasis (j : Fin 6) : Mat 4 4 :=
  let g := (cuspFrame j).val
  !![g 0 0,g 0 1,-g 0 1 * d j 2,-g 0 1 * d j 3;
     g 1 0,g 1 1,-g 1 1 * d j 2,-g 1 1 * d j 3;
     0,0,1,0; 0,0,0,1]

def jordan (j : Fin 6) : Mat 4 4 :=
  !![1,width j,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]

set_option maxHeartbeats 3000000 in
theorem split_matrix : ∀ j, localBasis j * globalBasis j = 1 ∧
    globalBasis j * localBasis j = 1 ∧ localBasis j * B j = jordan j * localBasis j := by
  decide +kernel

theorem wide_identity : localBasis 5 = 1 ∧ globalBasis 5 = 1 := by decide +kernel

/-- From the original fibre to the split cusp frame. -/
def gauge (j : Fin 6) (t : ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (w.1,botRow (cuspFrame j) t * w.2 - d j 2 * t * w.1)

def ungauge (j : Fin 6) (t : ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (w.1,(w.2 + d j 2 * t * w.1) / botRow (cuspFrame j) t)

theorem gauge_left (j : Fin 6) {t} (ht : t ∈ U) (w : ℂ × ℂ) :
    ungauge j t (gauge j t w) = w := by
  simp [gauge,ungauge,botRow_ne _ ht]

theorem gauge_right (j : Fin 6) {t} (ht : t ∈ U) (w : ℂ × ℂ) :
    gauge j t (ungauge j t w) = w := by
  refine Prod.ext rfl ?_
  dsimp only [gauge,ungauge]
  have hn := botRow_ne (cuspFrame j) ht
  field_simp
  ring

namespace Six
variable (S : Six)

def localPeriod (j : Fin 6) (u : ℂ) : ℂ :=
  -(((S.K j).x + S.a) * (cuspFrame j).val 1 1 -
    ((S.K j).y + S.b) * (cuspFrame j).val 0 1 + (S.L j).C u) / S.β

theorem localPeriod_hol (j) : AnalyticAt ℂ (S.localPeriod j) 0 :=
  (analyticAt_const.add (S.L j).holC).neg.div analyticAt_const S.β_ne

theorem σ_frame (j : Fin 6) :
    ∀ᶠ t in high, botRow (cuspFrame j) t * S.σ (mob (cuspFrame j) t) =
      (S.τ * d j 2 - d j 3) * t + S.localPeriod j (nome (width j) t) := by
  filter_upwards [S.proj_frame S.a S.b j] with t ht
  rw [S.adjusted_eq] at ht
  unfold σ τ localPeriod
  have hn := S.β_ne
  field_simp
  linear_combination -ht

theorem gauge_vector (j : Fin 6) :
    ∀ᶠ t in high, ∀ x : Vec 4,
      gauge j t (S.vector (mob (cuspFrame j) t) x) =
        periodHom t S.τ (S.localPeriod j (nome (width j) t)) (localBasis j *ᵥ x) := by
  filter_upwards [high_mem,S.σ_frame j] with t ht hσ x
  have hm := mob_times (cuspFrame j) ht
  simp [gauge,vector,periodHom,period,localBasis,dotProduct,Fin.sum_univ_four]
  unfold botRow topRow at *
  linear_combination -(x 1 : ℂ) * hm + (x 3 : ℂ) * hσ

theorem gauge_lattice (j : Fin 6) :
    ∀ᶠ t in high,
      gauge j t '' (lattice (mob (cuspFrame j) t) S.τ (S.σ (mob (cuspFrame j) t)) : Set (ℂ × ℂ)) =
        (lattice t S.τ (S.localPeriod j (nome (width j) t)) : Set (ℂ × ℂ)) := by
  filter_upwards [S.gauge_vector j] with t ht
  ext w
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(ht x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨_,⟨globalBasis j *ᵥ x,rfl⟩,?_⟩
    simpa only [mulVec_mulVec,(split_matrix j).1,one_mulVec] using! ht (globalBasis j *ᵥ x)

end Six


theorem frame_period (j : Fin 6) {t : ℂ} (ht : t ∈ U) :
    mob (generator j) (mob (cuspFrame j) t) = mob (cuspFrame j) (t+width j) ∧
    botRow (generator j) (mob (cuspFrame j) t) * botRow (cuspFrame j) t =
      botRow (cuspFrame j) (t+width j) := by
  constructor
  · rw [← mob_mul,conjugate,mob_mul,mob_T _ ht]
  · rw [← botRow_mul _ _ ht,conjugate,botRow_mul _ _ ht,mob_T _ ht,botRow_T,mul_one]

theorem frame_linear (j : Fin 6) {t : ℂ} (ht : t ∈ U) :
    (vp j - mob (cuspFrame j) t * vq j) * botRow (cuspFrame j) t = 1 := by
  rw [sub_mul,mul_right_comm (mob _ _),mob_times _ ht]
  unfold vp vq botRow topRow
  linear_combination complex_det (cuspFrame j)

theorem gauge_slope (j : Fin 6) {t : ℂ} (ht : t ∈ U) :
    Six.slope j (mob (cuspFrame j) t) * botRow (cuspFrame j) (t+width j) =
      d j 2 * (width j : ℂ) := by
  have ht' : t + (width j : ℂ) ∈ U := by change 0 < _; simpa using (show 0 < t.im from ht)
  obtain ⟨_,_,_,_,hp,hq⟩ := generator_entries j
  rw [Six.slope,(frame_period j ht).1]
  unfold column
  push_cast
  rw [hp,hq]
  linear_combination (d j 2 : ℂ) * (width j : ℂ) * frame_linear j ht'

theorem gauge_period (j : Fin 6) {t : ℂ} (ht : t ∈ U) (w : ℂ × ℂ) :
    gauge j (t+width j)
      (shear (botRow (generator j) (mob (cuspFrame j) t))
        (Six.slope j (mob (cuspFrame j) t)) w) = gauge j t w := by
  refine Prod.ext rfl ?_
  dsimp only [gauge,shear]
  rw [mul_add,← mul_assoc _ (Six.slope j _),mul_comm _ (Six.slope j _),gauge_slope j ht,
    ← (frame_period j ht).2]
  have hn := botRow_ne (generator j) (mob_maps (cuspFrame j) t)
  field_simp
  ring


namespace Six

variable (S : Six)

/-- In the frame the three-form coefficient in the nome variable is a
holomorphic unit. The derivative here is with respect to the frame variable. -/
theorem at_cusp (j : Fin 6) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in high, S.f (mob (cuspFrame j) t) / botRow (cuspFrame j) t ^ 3 =
        u (nome (width j) t) * deriv (nome (width j)) t := by
  have hn := width_pos j
  obtain ⟨v,hv,hv0,hv'⟩ := S.R.expansion hn (S.M.parameter j)
  refine ⟨fun z => v z / rate (width j),hv.div analyticAt_const (rate_ne hn),
    div_ne_zero hv0 (rate_ne hn),?_⟩
  filter_upwards [hv'] with t ht
  rw [← show slash S.f (cuspFrame j) t =
    S.f (mob (cuspFrame j) t) / botRow (cuspFrame j) t ^ 3 from rfl,ht,(nome_deriv _ _).deriv]
  have hr := rate_ne hn
  field_simp

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.split_matrix
#print axioms S3xS3.Analysis.Six.σ_frame
#print axioms S3xS3.Analysis.Six.gauge_lattice
#print axioms S3xS3.Analysis.gauge_period
#print axioms S3xS3.Analysis.Six.at_cusp
