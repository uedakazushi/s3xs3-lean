module
public import ThinCycles

/-! The second wide meridian and its primitive difference from the zero meridian. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Wide

def diagonal (j : ℤ) (u : ℂ) : ℂ × ℂ := (u,j*u)

theorem diagonal_jump (j : ℤ) (u t τ v : ℂ) :
    diagonal j u + periodHom t τ v (e₁ + j • v₆) = diagonal j (u+1) := by
  apply Prod.ext <;> simp [diagonal,periodHom,period,e₁,v₆]
  ring

theorem wide_nome (t : ℂ) (s : ℝ) :
    nome (width 5) (t + (width 5 : ℂ) * s) = E (t/19 + s) := by
  rw [width_wide,← E_nome19]
  push_cast
  congr 1
  ring

namespace Six
variable (S : Six)

theorem second_disc (u : ℂ) (hu : E u ∈ Metric.ball 0 (S.disc 5).r) :
    (S.broad true).view (triple 1 (E u) 1) =
      S.embed ((S.disc 5).point (E u) (diagonal S.angle.j u)) := by
  exact S.broad_live true hu (E_ne _) (x := triple 1 (E u) 1) (one_mul _) one_ne_zero
    u (S.angle.j * u) (by simp [panel,node,Wide.X,Wide.first,second])
      (by simp [panel,Wide.Y,second])

namespace VectorLift
variable {S} {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model} (L : S.VectorLift p)

/-- The extra section meets the other component over q=0. Its difference
from the original meridian is primitive even before forgetting the twist. -/
theorem wide_kill : e₁ + S.angle.j • v₆ ∈ L.killed := by
  let D := S.disc 5
  obtain ⟨t,hk,hq⟩ := ((L.edge_kill 5 (e₁ + S.angle.j • v₆)).and
    ((nome_zero (width_pos 5)).eventually (Metric.ball_mem_nhds 0 D.pos))).exists
  let u := fun s : ℝ => t/19 + (s:ℂ)
  let T := fun s : ℝ => t + (width 5 : ℂ) * s
  have ht : E (t/19) ∈ Metric.ball 0 D.r := by rwa [E_nome19,← width_wide]
  have hq' (s : ℝ) : E (u s) ∈ Metric.ball 0 D.r := turn_ball ht s
  have hn (s) : nome (width 5) (T s) ∈ Metric.ball 0 D.r := by
    rw [show nome (width 5) (T s) = E (u s) from wide_nome _ _]; exact hq' s
  let g := fun s : ℝ => triple 1 (E (u s)) 1
  have hu : Continuous u := continuous_const.add Complex.continuous_ofReal
  have hg : Continuous g := triple_cont continuous_const (E_cont.comp hu) continuous_const
  have hm (s) : g s ∈ (S.angle.patch D true).domain :=
    ⟨show node (g s) ∈ Metric.ball 0 D.r by simpa [g,node] using hq' s,one_ne_zero⟩
  have he : g 0 = g 1 := by simp [g,u,E_add,E_one]
  have hf : Continuous (fun s => L.edge 5 (T s) (diagonal S.angle.j (u s))) :=
    L.edge_cont 5 (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      (hu.prodMk (continuous_const.mul hu)) hn
  have h := (S.broad true).closes L.cover (node_radial D.pos punctured_plane one_ne_zero).invariant
    hg hm he (fun _ => rfl) hf (by
      intro s
      rw [L.edge_proj 5 (hn s),show nome (width 5) (T s) = E (u s) from wide_nome _ _]
      exact (S.second_disc _ (hq' s)).symm)
  apply hk (diagonal S.angle.j (t/19))
  rw [wide_identity.1,one_mulVec,diagonal_jump]
  simp only [u,T,Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,add_zero,
    L.edge_step 5 hq] at h
  exact h

theorem kill_e₁ : e₁ ∈ L.killed := by
  simpa only [add_sub_cancel_right] using L.killed.sub_mem L.wide_kill
    (L.killed.zsmul_mem L.first S.angle.j)

end VectorLift
end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.second_disc
#print axioms S3xS3.Analysis.Six.VectorLift.wide_kill
#print axioms S3xS3.Analysis.Six.VectorLift.kill_e₁
