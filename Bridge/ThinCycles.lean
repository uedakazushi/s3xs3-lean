module
public import Meridians

/-! Vanishing cycles in all five width-one fibres span the integral horizontal lattice. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix

set_option maxHeartbeats 1000000 in
theorem frame_first : ∀ i : Fin 5, globalBasis i.castSucc *ᵥ v₆ =
    liftBase (fun j => D j i.castSucc) := by decide +kernel

/-- The fixed right inverse of D uses only the first three columns. -/
theorem thin_generate (K : AddSubgroup (Vec 4))
    (h : ∀ i : Fin 5, globalBasis i.castSucc *ᵥ v₆ ∈ K) (x : Vec 2) : liftBase x ∈ K := by
  have he : liftBase (D *ᵥ (Decagon.S *ᵥ x)) =
      ∑ i : Fin 6, (Decagon.S *ᵥ x) i • liftBase (fun j => D j i) := by
    funext i
    rw [Finset.sum_apply]
    fin_cases i <;> simp [liftBase, mulVec, dotProduct, mul_comm]
  rw [mulVec_mulVec,DS,one_mulVec] at he
  rw [he]
  apply K.sum_mem
  intro i _
  cases i using Fin.lastCases with
  | last =>
    have hz : (Decagon.S *ᵥ x) (Fin.last 5) = 0 := by
      simp [Decagon.S,mulVec,dotProduct,Fin.sum_univ_two]
    rw [hz,zero_smul]
    exact K.zero_mem
  | cast i =>
    rw [← frame_first i]
    exact K.zsmul_mem (h i) _

namespace Six.VectorLift
variable {S : Six} {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model} (L : S.VectorLift p)

theorem thin_kill (i : Fin 5) : globalBasis i.castSucc *ᵥ v₆ ∈ L.killed := by
  let j := i.castSucc
  let D := S.disc j
  obtain ⟨t,hk,hq⟩ := ((L.edge_kill j (globalBasis j *ᵥ v₆)).and
    ((nome_zero (width_pos j)).eventually (Metric.ball_mem_nhds 0 D.pos))).exists
  let q := nome (width j) t
  have hn : q ≠ 0 := nome_ne _ _
  let g := fun s : ℝ => triple (E s) (q / E s) 0
  have he (s : ℝ) : node (g s) = q := mul_div_cancel₀ _ (E_ne _)
  have hg : Continuous g := by
    have ha := E_cont.comp Complex.continuous_ofReal
    exact triple_cont ha (continuous_const.div ha (fun s => E_ne _)) continuous_const
  have hd (t) : MapsTo (contract t) D.nodal.domain D.nodal.domain := by
    intro x hx
    exact ((node_radial D.pos (isPreconnected_univ (α := ℂ))
      (mem_univ 1)).invariant t (x := x) ⟨hx,trivial⟩).1
  have hf : Continuous (fun s : ℝ => L.edge j t (0,s)) :=
    L.edge_cont j continuous_const (continuous_const.prodMk Complex.continuous_ofReal) (fun _ => hq)
  have hm (s : ℝ) : g s ∈ D.nodal.domain := by
    change node (g s) ∈ Metric.ball 0 D.r
    rw [he]; exact hq
  have h := (S.thin i).closes L.cover hd hg hm (by simp [g,E_one]) (fun _ => rfl) hf
    (fun s => (L.edge_proj j hq _).trans (S.thin_live i hq hn 0 s).symm)
  apply hk 0
  rw [mulVec_mulVec,(split_matrix j).1,one_mulVec,zero_add]
  simp [periodHom,period,v₆] at h ⊢
  exact h

theorem horizontal (x : Vec 2) : liftBase x ∈ L.killed :=
  thin_generate L.killed L.thin_kill x

theorem first : v₆ ∈ L.killed := L.horizontal ![1,0]

end Six.VectorLift

end S3xS3.Analysis
#print axioms S3xS3.Analysis.frame_first
#print axioms S3xS3.Analysis.thin_generate
#print axioms S3xS3.Analysis.Six.VectorLift.thin_kill
#print axioms S3xS3.Analysis.Six.VectorLift.horizontal
