module
public import Nontrivial
public import S3xS3.Decagon.Jacobian

/-! Match the normalized affine periods with the fixed integral extension. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix

def column (j : Fin 6) (t : Fin 4) (r : Fin 2) : ℤ := D r j * d j t

theorem block (j : Fin 6) :
    B j = !![(generator j).val 0 0,(generator j).val 0 1,column j 2 0,column j 3 0;
             (generator j).val 1 0,(generator j).val 1 1,column j 2 1,column j 3 1;
             0,0,1,0; 0,0,0,1] := by
  revert j
  decide +kernel

theorem generator_entries (j : Fin 6) :
    ((generator j).val 0 0 : ℂ) = 1 - vp j * width j * vq j ∧
    ((generator j).val 0 1 : ℂ) = vp j * width j * vp j ∧
    ((generator j).val 1 0 : ℂ) = -vq j * width j * vq j ∧
    ((generator j).val 1 1 : ℂ) = 1 + vq j * width j * vp j ∧
    (D 0 j : ℂ) = vp j * width j ∧ (D 1 j : ℂ) = vq j * width j := by
  have h : ∀ j : Fin 6, let p := (cuspFrame j).val 0 0
                        let q := (cuspFrame j).val 1 0
                        let m : ℤ := width j
                        (generator j).val 0 0 = 1-p*m*q ∧ (generator j).val 0 1 = p*m*p ∧
                        (generator j).val 1 0 = -q*m*q ∧ (generator j).val 1 1 = 1+q*m*p ∧
                        D 0 j = p*m ∧ D 1 j = q*m := by decide +kernel
  unfold vp vq
  exact_mod_cast h j

namespace Six
variable (S : Six)

def coeffs := S.periods.exists.choose
def α := S.coeffs.1
def β := S.coeffs.2
def τ := -S.α / S.β
def a := -S.k 0 - 2*S.k 5
def b := S.k 5
def ξ (z : ℂ) := S.X z + S.a
def η (z : ℂ) := S.Y z + S.b
def σ (z : ℂ) := -S.proj S.a S.b z / S.β

theorem normalized :
    S.k 1 - 2*S.k 0 - 3*S.k 5 = S.α ∧
    S.k 2 - 2*S.k 0 - 5*S.k 5 = 2*S.α + 3*S.β ∧
    S.k 3 - 2*S.k 0 - 7*S.k 5 = S.α + 7*S.β ∧
    S.k 4 - S.k 0 - 5*S.k 5 = 4*S.β ∧
    S.β ≠ 0 ∧ S.τ^2 + S.τ + 5 = 0 ∧ S.τ.im ≠ 0 := S.periods.exists.choose_spec

theorem β_ne : S.β ≠ 0 := S.normalized.2.2.2.2.1
theorem τ_im : S.τ.im ≠ 0 := S.normalized.2.2.2.2.2.2
theorem τ_eq : S.τ^2 + S.τ + 5 = 0 := S.normalized.2.2.2.2.2.1

theorem σ_analytic : AnalyticOnNhd ℂ S.σ U :=
  fun z hz => (S.proj_analytic S.a S.b z hz).neg.div analyticAt_const S.β_ne

def family : Family U := familyOfPrimitives S.P S.τ_im S.a S.b

theorem adjusted_eq (j : Fin 6) :
    S.adjusted S.a S.b j = S.α * d j 2 + S.β * d j 3 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := S.normalized
  unfold adjusted a b
  fin_cases j <;> norm_num [d,vp_eq,vq_eq]
  · ring
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination h₄

theorem shifted (j : Fin 6) {z} (hz : z ∈ U) :
    S.ξ (mob (generator j) z) =
      (generator j).val 0 0 * S.ξ z + (generator j).val 0 1 * S.η z +
        S.α * column j 2 0 + S.β * column j 3 0 ∧
    S.η (mob (generator j) z) =
      (generator j).val 1 0 * S.ξ z + (generator j).val 1 1 * S.η z +
        S.α * column j 2 1 + S.β * column j 3 1 := by
  have h := S.action j hz
  simp only [values,step,Prod.mk.injEq] at h
  obtain ⟨haa,hab,hca,hcb,hp,hq⟩ := generator_entries j
  have hk := S.adjusted_eq j
  unfold adjusted at hk
  unfold ξ η column
  push_cast
  rw [h.1,h.2.1,haa,hab,hca,hcb,hp,hq]
  constructor
  · linear_combination vp j * (width j : ℂ) * hk
  · linear_combination vq j * (width j : ℂ) * hk

end Six


/-- Change of variables on the upper half-plane in the same model as Family. -/
def baseMap (g : ModularMatrix) : U ≃ₜ U where
  toFun z := ⟨mob g z, mob_maps _ _⟩
  invFun z := ⟨mob g⁻¹ z, mob_maps _ _⟩
  left_inv z := by
    apply Subtype.ext
    change mob g⁻¹ (mob g z) = _
    rw [← mob_mul,inv_mul_cancel,mob,one_smul,coe_of_mem z.property]
  right_inv z := by
    apply Subtype.ext
    change mob g (mob g⁻¹ z) = _
    rw [← mob_mul,mul_inv_cancel,mob,one_smul,coe_of_mem z.property]
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    (mob_analytic g).continuousOn).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
    (mob_analytic g⁻¹).continuousOn).subtype_mk _

theorem det_eq (g : ModularMatrix) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact g.det_coe

namespace Six
variable (S : Six)

/-- Monodromy on the whole marked family (not just an individual fibre). -/
def overlap (j : Fin 6) : Family.Overlap S.family S.family :=
  Family.Overlap.ofShear _ _ (baseMap (generator j))
    (A := S.α) (X := fun u => S.ξ u) (Y := fun u => S.η u)
    (X' := fun u => S.ξ (mob (generator j) u)) (Y' := fun u => S.η (mob (generator j) u))
    (det_eq (generator j)) S.β_ne (fun z => botRow_ne _ z.2)
    (fun z => mob_eq_div _ z.2) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun z => (S.shifted j z.2).1) (fun z => (S.shifted j z.2).2)
    (fun _ => 0) continuous_const

def slope (j : Fin 6) (z : ℂ) := column j 2 0 - mob (generator j) z * column j 2 1

theorem lattice_eq (j : Fin 6) {z} (hz : z ∈ U) :
    shear (botRow (generator j) z) (slope j z) '' (lattice z S.τ (S.σ z) : Set (ℂ × ℂ)) =
      (lattice (mob (generator j) z) S.τ (S.σ (mob (generator j) z)) : Set (ℂ × ℂ)) :=
  shear_lattice (det_eq (generator j)) (botRow_ne _ hz) (mob_eq_div _ hz)
    S.β_ne (S.shifted j hz).1 (S.shifted j hz).2

def vector (z : ℂ) (x : Vec 4) := periodHom z S.τ (S.σ z) x

theorem transport (j : Fin 6) {z : ℂ} (hz : z ∈ U) (x : Vec 4) :
    shear (botRow (generator j) z) (slope j z) (S.vector z x) =
      S.vector (mob (generator j) z) (B j *ᵥ x) := by
  obtain ⟨hx,hy⟩ := S.shifted j hz
  have h := period_transport (complex_det (generator j)) (botRow_ne _ hz) (mob_eq_div _ hz)
    S.β_ne hx hy (x 0 : ℂ) (x 1 : ℂ) (x 2 : ℂ) (x 3 : ℂ)
  rw [block]
  unfold vector
  simpa [periodHom,Matrix.mulVec,dotProduct,Fin.sum_univ_four,σ,τ,ξ,η,proj,slope,botRow] using! h

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.adjusted_eq
#print axioms S3xS3.Analysis.Six.shifted
#print axioms S3xS3.Analysis.Six.overlap
#print axioms S3xS3.Analysis.Six.lattice_eq
#print axioms S3xS3.Analysis.Six.transport
