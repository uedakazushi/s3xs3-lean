module
public import SmoothSheets
public import RemovableEdges
public import LogPaths
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Integration of every period difference on the punctured marked family. -/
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

theorem upper_contractible : ContractibleSpace U :=
  (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩

def scaleFibre : C(I × S.Vectors,S.Vectors) :=
  ⟨fun x ↦ (x.2.1,x.1.val • x.2.2),continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp continuous_fst).smul continuous_snd.snd)⟩

theorem radial_exact {b : One S.Vectors G} (hb : Closed b)
    (h : Exact (pull S.zeroMark b)) : Exact b := by
  have h₁ : slice S.scaleFibre 1 = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    change (x.1,(1:ℝ) • x.2) = x
    rw [one_smul]
  have h₀ : slice S.scaleFibre 0 = S.zeroMark.comp .fst := by
    apply ContinuousMap.ext
    intro x
    change (x.1,(0:ℝ) • x.2) = (x.1,0)
    rw [zero_smul]
  have he := hb.transport S.scaleFibre
  rw [h₁,h₀] at he
  obtain ⟨u,hu⟩ := h
  let v := fun x ↦ b (track S.scaleFibre x)
  refine ⟨fun x ↦ v x + u x.1,fun p ↦ ?_⟩
  have hp : b p - pull S.zeroMark b (ContinuousMap.fst.comp p) = v (p 1) - v (p 0) :=
    congrFun he p
  rw [hu] at hp
  change b p - (u (p 1).1 - u (p 0).1) = _ at hp
  change b p = v (p 1) + u (p 1).1 - (v (p 0) + u (p 0).1)
  rw [sub_eq_iff_eq_add.mp hp]
  abel

namespace RadialPrimitive
variable {S} {ω : Two S.Model G} (P : S.RadialPrimitive ω)

def baseDelta (v : Vec 4) := pull S.zeroMark (P.delta v)

theorem sheet_integral (hω : Solvable ω) (v : Vec 4) (g : Γ) :
    ∃ a : ℂ → G, ∀ p : C(I,S.active), (∀ t, (p t).val ∈ S.sheet g) →
      P.baseDelta v p = a (S.affine (p 1).val) - a (S.affine (p 0).val) := by
  obtain ⟨w,hw⟩ := P.delta_back g v
  obtain ⟨a,ha,ht⟩ := P.mid_integral hω w
  obtain ⟨u,hu⟩ := S.mid.through_q (fun z ↦ a (z,0)) (fun z ↦ ht (z,0))
  refine ⟨u,?_⟩
  intro p hp
  let _ := contract_I
  let _ : LocallyPathConnectedSpace I :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  let q := S.affine.comp ((ContinuousMap.subtypeVal S.active).comp p)
  obtain ⟨z,hz⟩ := S.mid.lift q (fun t ↦ (hp t).1) (fun t ↦ (p t).property)
  have hq (t) : E (z t).val = S.affine (p t).val := hz t
  rw [← hq, ← hq, hu, hu]
  have h₁ : S.zeroMark.comp p = (S.act g).comp (S.zeroMark.comp (S.midBase.comp z)) := by
    rw [S.sheet_lift hp hq]
    exact ContinuousMap.ext (fun t ↦ (S.act_zero g _).symm)
  change P.delta v (S.zeroMark.comp p) = _
  rw [h₁]
  change pull (S.act g) (P.delta v) (S.zeroMark.comp (S.midBase.comp z)) = _
  rw [hw]
  exact ha (z.prodMk (.const I 0))

theorem base_exact (hω : Solvable ω) (v) : Exact (P.baseDelta v) := by
  let _ := upper_contractible
  choose a ha using P.sheet_integral hω v
  let u (z : S.active) := a (S.label z.val) (S.affine z.val)
  apply removable S.active_open ((P.delta_closed v).pull S.zeroMark) u
  intro z hz
  have he : S.affine z = 0 := not_not.mp hz
  obtain ⟨g,hg⟩ := S.sheet_exists (z := z) (by rw [he]; exact S.mid.center)
  refine ⟨S.sheet g,S.sheet_open g,hg,?_⟩
  intro p hp
  change P.baseDelta v p = u (p 1) - u (p 0)
  unfold u
  rw [S.label_eq (hp 1), S.label_eq (hp 0)]
  exact ha g p hp

theorem integrated (hω : Solvable ω) (v) :
    ∃ a, Rel P.b P.b (S.advance v) a :=
  S.radial_exact (P.delta_closed v) (P.base_exact hω v)

end RadialPrimitive

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.radial_exact
#print axioms S3xS3.Analysis.Six.RadialPrimitive.sheet_integral
#print axioms S3xS3.Analysis.Six.RadialPrimitive.base_exact
#print axioms S3xS3.Analysis.Six.RadialPrimitive.integrated
