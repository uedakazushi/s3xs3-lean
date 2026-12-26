module
public import WideLattice

/-! Volume and orbit equations in the multiplicative coordinates of the wide end. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

namespace Wide.Angle
variable {S : Six} (θ : Angle S) (D : S.Disc 5)

def encode (x : ComplexModel) :=
  triple (x 0) (X θ.j (x 1) (x 2)) (Y θ.j (x 1) (x 2))

theorem encode_eq :
    θ.encode = vertical E E (1-θ.j/19) (1/19) (-↑θ.j/19) (1/19) := by
  funext x
  simp only [encode,vertical,X,Y,first,second]
  congr 2 <;> ring

theorem encode_hol (x) : ContDiffAt ℂ ω θ.encode x := by
  rw [θ.encode_eq]
  exact vertical_hol (E_hol _) (E_hol _)

theorem encode_jac (x) :
    jac θ.encode x = Sheet.kappa^2 * θ.encode x 1 * θ.encode x 2 / 19 := by
  rw [θ.encode_eq,vertical_jac _ _ _ _ _ _ _ (E_hol _) (E_hol _)]
  simp only [vertical,triple₁,triple₂,E_deriv]
  ring

def torus (x : ComplexModel) := D.point (x 0) (decode θ.j (x 1) (x 2))
def torCoeff (x : ComplexModel) := D.u (x 0) * 19 / (Sheet.kappa^2 * x 1 * x 2)

theorem point_eq {q : ℂ} (hq : q ∈ Metric.ball 0 D.r) (hn : q ≠ 0)
    (z w a b : ℂ) :
    D.point q (z,w) = D.point q (a,b) ↔
      ∃ k ∈ Set.Ico (0 : ℤ) 19, ∃ m l : ℤ,
        X θ.j a b = θ.A k m q * q ^ l * X θ.j z w ∧
        Y θ.j a b = θ.B k m q * q ^ l * Y θ.j z w := by
  rw [D.point_eq hq hn hq hn,and_iff_right rfl,width_wide]
  have hh := θ.residual_iff (liftNome 19 q) z w a b
  dsimp only at hh
  rw [nome_lift (by decide) hn] at hh
  exact hh

theorem torus_eq {x y : ComplexModel}
    (hx : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0)
    (h₁ : x 1 ≠ 0) (h₂ : x 2 ≠ 0) (hy : y 0 = x 0)
    (h₃ : y 1 ≠ 0) (h₄ : y 2 ≠ 0) :
    θ.torus D x = θ.torus D y ↔
      ∃ k ∈ Set.Ico (0 : ℤ) 19, ∃ m l : ℤ,
        y 1 = θ.A k m (x 0) * (x 0) ^ l * x 1 ∧
        y 2 = θ.B k m (x 0) * (x 0) ^ l * x 2 := by
  rw [torus,torus,hy]
  have h := θ.point_eq D hx hn (decode θ.j (x 1) (x 2)).1 (decode θ.j (x 1) (x 2)).2
    (decode θ.j (y 1) (y 2)).1 (decode θ.j (y 1) (y 2)).2
  simp only [decode_first _ h₁,decode_second _ h₂,decode_first _ h₃,decode_second _ h₄] at h
  exact h

theorem torus_encode {x : ComplexModel} (hx : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0) :
    D.param x = θ.torus D (θ.encode x) := by
  let p := decode θ.j (X θ.j (x 1) (x 2)) (Y θ.j (x 1) (x 2))
  apply (θ.point_eq D hx hn (x 1) (x 2) p.1 p.2).mpr
  refine ⟨0,by constructor <;> decide,0,0,?_⟩
  unfold p
  rw [decode_first _ (show X θ.j (x 1) (x 2) ≠ 0 from E_ne _),
    decode_second _ (show Y θ.j (x 1) (x 2) ≠ 0 from E_ne _)]
  simp [A,B,phase]

theorem encode_change {x : ComplexModel} (hx : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0) :
    Change D.param (θ.torus D) D.coeff (torCoeff D) x (θ.encode x) := by
  refine ⟨θ.encode,rfl,θ.encode_hol _,?_,?_⟩
  · filter_upwards [(tube_open Metric.isOpen_ball).eventually_mem
      (show x ∈ tube (Metric.ball 0 D.r) from hx),(ev_cont 0).continuousAt.eventually_ne hn]
      with y hy hn'
    exact θ.torus_encode D hy hn'
  · rw [θ.encode_jac,torCoeff,Six.Disc.coeff]
    have h₁ : θ.encode x 1 ≠ 0 := E_ne _
    have h₂ : θ.encode x 2 ≠ 0 := E_ne _
    have hκ := Sheet.kappa_ne
    rw [show θ.encode x 0 = x 0 from rfl]
    field_simp

theorem torus_fits {x : ComplexModel} (hx : x 0 ∈ Metric.ball 0 D.r) (hn : x 0 ≠ 0)
    (h₁ : x 1 ≠ 0) (h₂ : x 2 ≠ 0) : S.Fits (θ.torus D) (torCoeff D) x := by
  let p := decode θ.j (x 1) (x 2)
  let y := triple (x 0) p.1 p.2
  have h := θ.encode_change D (x := y) hx hn
  have he : θ.encode y = x :=
    triple_ext rfl (decode_first _ h₁) (decode_second _ h₂)
  rw [he] at h
  exact (D.fits (x := y) hx hn).pre (h.symm (D.hol _ hx).2.2.2.1)

end Wide.Angle

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Wide.Angle.encode_jac
#print axioms S3xS3.Analysis.Wide.Angle.torus_eq
#print axioms S3xS3.Analysis.Wide.Angle.torus_fits
