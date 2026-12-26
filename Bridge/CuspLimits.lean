module
public import CuspIntegrals

/-! Common limits along a vertical ray and its parabolic translate. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

def ray (a : ℝ) (k : ℕ) : ℂ := ((k+1 : ℕ) : ℂ) * Complex.I + a

theorem ray_mem (a : ℝ) (k : ℕ) : ray a k ∈ U := by
  change 0 < (ray a k).im
  simp [ray]
  positivity

theorem ray_high (a : ℝ) : Tendsto (ray a) atTop high := by
  rw [high,tendsto_comap_iff]
  simpa [Function.comp_def,ray] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

variable {n : ℕ} {g : ModularMatrix} {f X Y H : ℂ → ℂ}

/-- Exponential decay along the vertical line dominates its affine factor. -/
theorem ray_decay (hn : 0 < n) (a : ℝ) :
    Tendsto (fun k => ray a k * nome n (ray a k)) atTop (𝓝 0) := by
  have hlt : ‖nome n Complex.I‖ < 1 := by
    have h := Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
      (show 0 < Complex.I.im by simp)
    simpa only [nome_eq,Sheet.q,coe_I] using (show ‖nome n UpperHalfPlane.I‖ < 1 by
      rw [nome_eq]; exact h)
  have h₀ : Tendsto (fun k : ℕ => (k : ℂ) * nome n Complex.I ^ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul,Complex.norm_natCast,norm_pow] using
      tendsto_self_mul_const_pow_of_lt_one (norm_nonneg _) hlt
  have h₁ := ((h₀.comp (tendsto_add_atTop_nat 1)).mul_const Complex.I).mul_const (nome n a)
  have h₂ := ((nome_zero hn).comp (ray_high a)).const_mul (a : ℂ)
  rw [zero_mul,zero_mul] at h₁
  rw [mul_zero] at h₂
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr ?_
  intro k
  have he : nome n (ray a k) = nome n Complex.I ^ (k+1) * nome n a := by
    unfold nome ray
    rw [mul_add,Complex.exp_add,← Complex.exp_nat_mul]
    congr 2
    ring
  simp only [Function.comp_apply,he]
  unfold ray
  ring

theorem Integrals.row_limit (L : Integrals f g n) (hn : 0 < n) (a : ℝ) (p r : ℂ) :
    Tendsto (rowPrimitive L p r ∘ ray a) atTop (𝓝 0) := by
  obtain ⟨u,hu,_,he⟩ := simple_factor L.holB L.zeroB L.simpleB
  have ht := (nome_zero hn).comp (ray_high a)
  have hB := L.holB.continuousAt.tendsto.comp ht
  have hC := L.holC.continuousAt.tendsto.comp ht
  rw [L.zeroB] at hB
  rw [L.zeroC] at hC
  have h := ((((ray_decay hn a).mul (hu.continuousAt.tendsto.comp ht)).const_mul p).add
    (hB.const_mul r)).add (hC.const_mul p)
  simp only [zero_mul,mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually he] with k hk
  simp only [Function.comp_apply] at hk
  simp only [Function.comp_apply,rowPrimitive,hk]
  ring

variable {L : Integrals f g n}

theorem Constants.limits (K : Constants X Y H L) (hn : 0 < n) (a : ℝ) :
    Tendsto (X ∘ mob g ∘ ray a) atTop (𝓝 K.x) ∧
    Tendsto (Y ∘ mob g ∘ ray a) atTop (𝓝 K.y) ∧
    Tendsto (H ∘ mob g ∘ ray a) atTop (𝓝 K.h) := by
  have hx : Tendsto (X ∘ mob g ∘ ray a) atTop (𝓝 K.x) := by
    simpa only [add_zero] using ((L.row_limit hn a (g.val 0 0) (g.val 0 1)).const_add K.x).congr'
      (show _ =ᶠ[atTop] X ∘ mob g ∘ ray a from
        ((ray_high a).eventually K.first).mono fun _ h => h.symm)
  have hy : Tendsto (Y ∘ mob g ∘ ray a) atTop (𝓝 K.y) := by
    simpa only [add_zero] using ((L.row_limit hn a (g.val 1 0) (g.val 1 1)).const_add K.y).congr'
      (show _ =ᶠ[atTop] Y ∘ mob g ∘ ray a from
        ((ray_high a).eventually K.second).mono fun _ h => h.symm)
  refine ⟨hx,hy,?_⟩
  have hd := L.holD.continuousAt.tendsto.comp ((nome_zero hn).comp (ray_high a))
  have hh := ((((hy.sub_const K.y).const_mul K.x).sub
    ((hx.sub_const K.x).const_mul K.y)).add hd).const_add K.h
  simp only [L.zeroD,sub_self,mul_zero,add_zero] at hh
  exact hh.congr' (((ray_high a).eventually K.third).mono fun _ h => h.symm)


theorem ray_translate {a : ModularMatrix} (ha : a * g = g * ModularGroup.T ^ (n : ℤ)) :
    mob a ∘ mob g ∘ ray 0 = mob g ∘ ray n := by
  funext k
  simp only [Function.comp_apply,← mob_mul a g,ha,mob_mul g,mob_T _ (ray_mem 0 k)]
  simp [ray]

theorem Constants.common (K : Constants X Y H L) (hn : 0 < n) {a : ModularMatrix}
    (ha : a * g = g * ModularGroup.T ^ (n : ℤ)) :
    CommonLimit (mob a) (mob g ∘ ray 0) X K.x ∧
    CommonLimit (mob a) (mob g ∘ ray 0) Y K.y ∧
    CommonLimit (mob a) (mob g ∘ ray 0) H K.h := by
  obtain ⟨hx,hy,hh⟩ := K.limits hn 0
  obtain ⟨hx',hy',hh'⟩ := K.limits hn n
  rw [← ray_translate ha] at hx' hy' hh'
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hh,hh'⟩⟩

def vp (j : Fin 6) : ℂ := (cuspFrame j).val 0 0
def vq (j : Fin 6) : ℂ := (cuspFrame j).val 1 0

private theorem parabolic_matrix :
    ∀ j : Fin 6, let p := (cuspFrame j).val 0 0
                 let q := (cuspFrame j).val 1 0
                 let m : ℤ := width j
                 (generator j).val = !![1-p*m*q,p*m*p; -q*m*q,1+q*m*p] := by
  decide +kernel

theorem generator_rows (j : Fin 6) (z : ℂ) :
    topRow (generator j) z = z+vp j*(width j*(vp j-vq j*z)) ∧
    botRow (generator j) z = 1+vq j*(width j*(vp j-vq j*z)) := by
  unfold topRow botRow vp vq
  rw [parabolic_matrix]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply]
  push_cast
  constructor <;> ring

/-- One choice of the global root and all primitives, with constants
for the six *prescribed* cusps in the same coordinate. -/
structure Six where
  M : Marking
  f : ℂ → ℂ
  X : ℂ → ℂ
  Y : ℂ → ℂ
  H : ℂ → ℂ
  R : Root M.base f
  P : PrimitiveData f X Y H
  L : ∀ j, Integrals f (cuspFrame j) (width j)
  K : ∀ j, Constants X Y H (L j)

namespace Six

theorem exists_six : Nonempty Six := by
  obtain ⟨M⟩ := Marking.exists_marking
  obtain ⟨f,X,Y,H,hR,hP⟩ := M.base.exists_root
  let L := fun j => Classical.choice
    ((hR.expansion (width_pos j) (M.parameter j)).integrate (width_pos j))
  exact ⟨M,f,X,Y,H,hR,hP,L,fun j => Classical.choice ((L j).constants hP)⟩

variable (S : Six)

def k (j : Fin 6) := vq j * (S.K j).x - vp j * (S.K j).y

def cusp (j : Fin 6) : Cusp S.f S.X S.Y S.H (vp j) (vq j) (width j) (S.k j) where
  g := mob (generator j)
  maps := fun z _ => mob_maps _ z
  mobius := by
    intro z hz
    rw [← (generator_rows j z).2,← (generator_rows j z).1]
    exact mob_times _ hz
  jac := fun z hz => (generator_rows j z).2.symm.trans_ne (botRow_ne _ hz)
  weight := by
    intro z hz
    rw [← (generator_rows j z).2]
    exact S.R.generator_weight j z hz
  seq := mob (cuspFrame j) ∘ ray 0
  mem := fun _ => mob_maps _ _
  a := (S.K j).x
  b := (S.K j).y
  c := (S.K j).h
  hx := ((S.K j).common (width_pos j) (conjugate j)).1
  hy := ((S.K j).common (width_pos j) (conjugate j)).2.1
  hh := ((S.K j).common (width_pos j) (conjugate j)).2.2
  coeff := rfl

theorem action (j : Fin 6) {z : ℂ} (hz : z ∈ U) :
    values S.X S.Y S.H (mob (generator j) z) =
      Decagon.Period.step (vp j) (vq j) (width j) (S.k j) (values S.X S.Y S.H z) :=
  (S.cusp j).action S.P hz


theorem vp_eq (j : Fin 6) :
    vp j = (( ![-2,-1,1,3,3,1] : Fin 6 → ℤ) j : ℂ) := by
  exact congrArg (Int.cast (R := ℂ)) ((by decide +kernel :
    ∀ j, (cuspFrame j).val 0 0 = ![-2,-1,1,3,3,1] j) j)

theorem vq_eq (j : Fin 6) :
    vq j = (( ![1,2,2,2,1,0] : Fin 6 → ℤ) j : ℂ) := by
  exact congrArg (Int.cast (R := ℂ)) ((by decide +kernel :
    ∀ j, (cuspFrame j).val 1 0 = ![1,2,2,2,1,0] j) j)

theorem width_eq : width = ![1,1,1,1,1,19] := funext (by decide +kernel)

def c0 : Cusp S.f S.X S.Y S.H (-2) 1 1 (S.k 0) := by
  simpa [vp_eq,vq_eq,width_eq] using S.cusp 0

def c1 : Cusp S.f S.X S.Y S.H (-1) 2 1 (S.k 1) := by
  simpa [vp_eq,vq_eq,width_eq] using S.cusp 1

def c2 : Cusp S.f S.X S.Y S.H 1 2 1 (S.k 2) := by
  simpa [vp_eq,vq_eq,width_eq] using S.cusp 2

def c3 : Cusp S.f S.X S.Y S.H 3 2 1 (S.k 3) := by
  simpa [vp_eq,vq_eq,width_eq] using S.cusp 3

def c4 : Cusp S.f S.X S.Y S.H 3 1 1 (S.k 4) := by
  simpa [vp_eq,vq_eq,width_eq] using S.cusp 4

def c5 : Cusp S.f S.X S.Y S.H 1 0 19 (S.k 5) := by
  simpa [vp_eq,vq_eq,width_eq] using S.cusp 5

open Decagon.Period

/-- Actual simultaneous closure at every point for the marked polynomial model. -/
theorem fixed {z} (hz : z ∈ U) :
    fullCircuit (S.k 0) (S.k 1) (S.k 2) (S.k 3) (S.k 4) (S.k 5)
      (values S.X S.Y S.H z) = values S.X S.Y S.H z :=
  fixed_from_six S.P S.c0 S.c1 S.c2 S.c3 S.c4 S.c5 hz

theorem coboundary {a b : ℂ} (h : S.k 0 = -2*b-a ∧ S.k 1 = -b-2*a ∧ S.k 2 = b-2*a ∧
    S.k 3 = 3*b-2*a ∧ S.k 4 = 3*b-a ∧ S.k 5 = b) (j : Fin 6) :
    S.k j = vp j * b - vq j * a := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  fin_cases j <;> simp [vp_eq,vq_eq,h₀,h₁,h₂,h₃,h₄,h₅]

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Constants.common
#print axioms S3xS3.Analysis.Six.exists_six
#print axioms S3xS3.Analysis.Six.cusp
#print axioms S3xS3.Analysis.Six.fixed
