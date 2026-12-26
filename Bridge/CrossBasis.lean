module
public import EdgeCharts
public import RadialCharts

/-! Neighborhood bases respecting one or two coordinate hyperplanes. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Cochains

theorem AdaptedAt.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Set X} {Q : Set Y} {x : X} {y : Y} (h : AdaptedAt P x) (k : AdaptedAt Q y) :
    AdaptedAt (P ×ˢ Q) (x,y) := by
  intro W hW
  obtain ⟨V,hV,D,hD,hd⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨V',ho,hx,hv,hs,hc⟩ := h V hV
  obtain ⟨D',ho',hy,hd',hs',hc'⟩ := k D hD
  refine ⟨V' ×ˢ D',ho.prod ho',⟨hx,hy⟩,(prod_mono hv hd').trans hd,
    (Homeomorph.Set.prod V' D').contractibleSpace_iff.mpr inferInstance,?_⟩
  rw [prod_inter_prod]
  exact hc.prod hc'

theorem adapted_ball {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Set X} {x : X} (h : P ∈ 𝓝 x) : AdaptedAt P x := by
  intro V hV
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hV h)
  have he : (Metric.ball x r).Nonempty := ⟨x,Metric.mem_ball_self hr⟩
  refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hr,hd.trans inter_subset_left,
    (convex_ball x r).contractibleSpace he,?_⟩
  rw [inter_eq_self_of_subset_left (hd.trans inter_subset_right)]
  exact (convex_ball x r).isPathConnected he

theorem adapted_punctured (z : ℂ) : AdaptedAt {w | w ≠ 0} z := by
  have ho : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  by_cases hz : z = 0
  · subst z
    intro V hV
    obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hr,hd,
      (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,Metric.mem_ball_self hr⟩,
      (Metric.isOpen_ball.inter ho).isConnected_iff_isPathConnected.mp
        ⟨small_unit hr,punctured_preconnected hr⟩⟩
  exact adapted_ball (ho.mem_nhds hz)

end Cochains

def tripleHomeo : ℂ × ℂ × ℂ ≃ₜ ComplexModel where
  toFun p := triple p.1 p.2.1 p.2.2
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv := triple_e
  continuous_toFun := triple_cont continuous_fst
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  continuous_invFun := (ev_cont 0).prodMk ((ev_cont 1).prodMk (ev_cont 2))

theorem adapted_smooth (x : ComplexModel) : AdaptedAt {y | y 0 ≠ 0} x := by
  have h := (adapted_punctured (x 0)).prod
    (adapted_ball (x := (x 1,x 2)) (P := univ) univ_mem)
  rw [← tripleHomeo.apply_symm_apply x]
  exact h.map tripleHomeo.isLocalHomeomorph.isLocalHomeomorphOn isOpen_univ (mem_univ _)
    (fun _ _ ↦ ⟨fun hz ↦ ⟨hz,trivial⟩,And.left⟩)

theorem adapted_cross (x : ComplexModel) : AdaptedAt {y | node y ≠ 0} x := by
  have h := (adapted_punctured (x 0)).prod ((adapted_punctured (x 1)).prod
    (adapted_ball (x := x 2) (P := univ) univ_mem))
  rw [← tripleHomeo.apply_symm_apply x]
  apply h.map tripleHomeo.isLocalHomeomorph.isLocalHomeomorphOn isOpen_univ (mem_univ _)
  exact fun _ _ ↦ ⟨fun hz ↦ ⟨(node_ne hz).1,(node_ne hz).2,trivial⟩,
    fun hz ↦ mul_ne_zero hz.1 hz.2.1⟩

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.AdaptedAt.prod
#print axioms S3xS3.Analysis.adapted_smooth
#print axioms S3xS3.Analysis.adapted_cross
