module
public import CentralCaps
public import VectorActions

/-! The pairwise disjoint marked sheets of the ordinary disc. -/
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

def affine : C(U,ℂ) :=
  ⟨fun z ↦ S.M.base.x (halfPlane.symm z),S.M.base.continuous_x.comp halfPlane.symm.continuous⟩

theorem affine_locally_injective : IsLocallyInjective S.affine := by
  intro z
  obtain ⟨V,hV,hz,h⟩ := S.M.covering.isLocalHomeomorph.isLocallyInjective (halfPlane.symm z)
  exact ⟨halfPlane.symm ⁻¹' V,hV.preimage halfPlane.symm.continuous,hz,
    fun _ ha _ hb he ↦ halfPlane.symm.injective (h ha hb (Subtype.ext he))⟩

theorem affine_move (g : Γ) (z) : S.affine (baseMap g.val z) = S.affine z :=
  congrArg S.baseX (S.raw_smul g z 0)

theorem affine_mark {q} (hq : q ∈ S.mid.disk) : S.affine (S.ordinary.mark q) = q := by
  change S.baseX (S.raw (S.ordinary.mark q) 0) = q
  rw [S.ordinary.mark_raw hq,S.ordinary.fibre_base hq]

def sheet (g : Γ) := {z : U | S.affine z ∈ S.mid.disk ∧
  baseMap g.val (S.ordinary.mark (S.affine z)) = z}

theorem sheet_unique {g h : Γ} {z} (hg : z ∈ S.sheet g) (hh : z ∈ S.sheet h) : g = h := by
  let y := S.ordinary.mark (S.affine z)
  apply IsCancelSMul.right_cancel' g h (halfPlane.symm y)
  exact (baseMap_smul g.val y).symm.trans
    ((congrArg halfPlane.symm (hg.2.trans hh.2.symm)).trans (baseMap_smul h.val y))

theorem sheet_exists {z} (hz : S.affine z ∈ S.mid.disk) : ∃ g, z ∈ S.sheet g := by
  obtain ⟨g,hg,-⟩ := S.M.unique_move (z := halfPlane.symm z)
    (w := halfPlane.symm (S.ordinary.mark (S.affine z))) (S.affine_mark hz).symm
  refine ⟨g,hz,halfPlane.symm.injective ?_⟩
  rw [baseMap_smul]
  exact hg

theorem sheet_open (g : Γ) : IsOpen (S.sheet g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨V,hV,hz',hinj⟩ := S.affine_locally_injective z
  have hc : ContinuousAt (fun w ↦ baseMap g.val (S.ordinary.mark (S.affine w))) z :=
    (baseMap g.val).continuous.continuousAt.comp
      ((S.ordinary.mark_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz.1)).comp
        S.affine.continuous.continuousAt)
  filter_upwards [hV.mem_nhds hz',hc (hV.mem_nhds (by dsimp only; rw [hz.2]; exact hz')),
    S.affine.continuous.continuousAt (Metric.isOpen_ball.mem_nhds hz.1)] with w hw ha hb
  refine ⟨hb,hinj ha hw ?_⟩
  exact (S.affine_move g _).trans (S.affine_mark hb)

def label (z : U) : Γ := by
  classical
  exact if h : S.affine z ∈ S.mid.disk then (S.sheet_exists h).choose else 1

theorem label_eq {g : Γ} {z} (hz : z ∈ S.sheet g) : S.label z = g := by
  unfold label
  rw [dite_eq_left hz.1]
  exact S.sheet_unique (S.sheet_exists hz.1).choose_spec hz

theorem sheet_lift {g : Γ} {p : C(I,S.active)}
    (hp : ∀ t, (p t).val ∈ S.sheet g) {u : C(I,S.mid.logs)}
    (hu : ∀ t, E (u t).val = S.affine (p t).val) :
    p = (S.actBase g).comp (S.midBase.comp u) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change (p t).val = baseMap g.val (S.ordinary.mark (E (u t).val))
  rw [hu]
  exact (hp t).2.symm

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.sheet_unique
#print axioms S3xS3.Analysis.Six.sheet_exists
#print axioms S3xS3.Analysis.Six.sheet_open
#print axioms S3xS3.Analysis.Six.sheet_lift
