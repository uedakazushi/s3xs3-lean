module
public import CoreBoundary
public import NodeEdges

/-! Contractible parametrizations of all boundary charts and their transverse discs. -/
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

theorem Display.reparam_local {S : Six} {P : Patch S.Regular} (D : S.Display P)
    {Y : Type} [TopologicalSpace Y] {f : Y → ComplexModel}
    (hf : IsLocalHomeomorph f) (hp : ∀ y, f y ∈ P.domain) :
    IsLocalHomeomorph (D.view ∘ f) :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (D.homeo.comp hf.isLocalHomeomorphOn (fun y _ ↦ hp y))

theorem smoothMap_local : IsLocalHomeomorph
    (fun p : S.mid.Solid ↦ S.central.view (triple p.1.val p.2.1 p.2.2)) := by
  have h : IsOpen S.mid.disk := Metric.isOpen_ball
  exact S.central.reparam_local (tripleHomeo.isLocalHomeomorph.comp
    (h.isOpenEmbedding_subtypeVal.prodMap (Homeomorph.refl W).isOpenEmbedding).isLocalHomeomorph)
    (fun p ↦ p.1.property)

def smoothMap : C(S.mid.Solid,S.Model) := ⟨_,S.smoothMap_local.continuous⟩

theorem smoothMap_mem (p) : S.smoothMap p ∈ S.openPart ↔ p.1.val ≠ 0 :=
  S.central_mem (x := triple p.1.val p.2.1 p.2.2) p.1.property

theorem thinMap_local (i : Fin 5) : IsLocalHomeomorph
    (fun p : (S.rad i.castSucc).cross ↦ (S.thin i).view p.val) :=
  (S.thin i).reparam_local (S.rad i.castSucc).cross_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (fun p ↦ S.rad_mem _ ⟨node p.val,p.property⟩)

def thinMap (i : Fin 5) : C((S.rad i.castSucc).cross,S.Model) :=
  ⟨_,(S.thinMap_local i).continuous⟩

theorem thinMap_mem (i : Fin 5) (p) : S.thinMap i p ∈ S.openPart ↔ node p.val ≠ 0 :=
  S.thin_mem i (S.rad_mem _ ⟨node p.val,p.property⟩)

theorem broadMap_local (i : Bool) : IsLocalHomeomorph
    (fun p : (S.rad 5).cross ↦ (S.broad i).view (expLast p.val)) := by
  have he : IsLocalHomeomorph expLast := by
    intro x
    exact jac_local (expLast_hol x)
      (by rw [expLast_jac]; exact mul_ne_zero Sheet.kappa_ne (E_ne _)) _ rfl
  exact (S.broad i).reparam_local
    (he.comp (S.rad 5).cross_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    (fun p ↦ ⟨S.rad_mem _ ⟨node p.val,p.property⟩,E_ne _⟩)

def broadMap (i : Bool) : C((S.rad 5).cross,S.Model) :=
  ⟨_,(S.broadMap_local i).continuous⟩

theorem broadMap_mem (i : Bool) (p) : S.broadMap i p ∈ S.openPart ↔ node p.val ≠ 0 :=
  S.broad_mem i (x := expLast p.val) (S.rad_mem _ ⟨node p.val,p.property⟩) (E_ne _)

theorem thin_right (i : Fin 5) (z) : S.firstPath i.castSucc z =
    S.thinMap i ((S.rad i.castSucc).rightAxis ((S.rad i.castSucc).q z)) := by
  rw [S.first_point]
  have h := S.thin_live i (S.rad_mem i.castSucc ((S.rad i.castSucc).q z)) (E_ne _) 0 0
  rw [E_zero,div_one] at h
  exact h.symm

theorem thin_left (i : Fin 5) (z) : S.firstPath i.castSucc z =
    S.thinMap i ((S.rad i.castSucc).leftAxis ((S.rad i.castSucc).q z)) := by
  let q := E z.val
  have hq : q ∈ Metric.ball 0 (S.disc i.castSucc).r :=
    S.rad_mem _ ((S.rad i.castSucc).q z)
  let a := triple 1 q 0
  let b := triple q 1 0
  have ha : node a = q := one_mul _
  have hb : node b = q := mul_one _
  have h₁ : node a ∈ Metric.ball 0 (S.disc i.castSucc).r := ha.symm ▸ hq
  have h₂ : node b ∈ Metric.ball 0 (S.disc i.castSucc).r := hb.symm ▸ hq
  have hn₁ : node a ≠ 0 := ha.symm ▸ E_ne z.val
  have hn₂ : node b ≠ 0 := hb.symm ▸ E_ne z.val
  rw [S.thin_right]
  change (S.thin i).view a = (S.thin i).view b
  rw [(S.thin i).onLive a h₁ hn₁,(S.thin i).onLive b h₂ hn₂]
  apply congrArg S.embed
  apply ((S.disc i.castSucc).simple_eq (by simp [width]) h₁ h₂ hn₁ hn₂).mpr
  refine ⟨ha.trans hb.symm,0,0,1,by simp [a,b],?_⟩
  rw [ha]; simp [a,b,Disc.multiplier]


open Wide

theorem broad_zero (z) : S.firstPath 5 z =
    S.broadMap false ((S.rad 5).rightAxis ((S.rad 5).q z)) := by
  rw [S.first_point]
  change _ = (S.broad false).view (triple 1 (E z.val) (E 0))
  rw [E_zero]
  exact (S.broad_live false (S.rad_mem 5 ((S.rad 5).q z)) (E_ne _)
    (x := triple 1 (E z.val) 1) (one_mul _) one_ne_zero 0 0
    (by simp [panel,Wide.X,first,second]) (by simp [panel,Wide.Y,second])).symm

theorem broad_diag (z) : S.widePath z =
    S.broadMap true ((S.rad 5).rightAxis ((S.rad 5).q z)) := by
  rw [S.wide_point]
  change _ = (S.broad true).view (triple 1 (E z.val) (E 0))
  rw [E_zero]
  exact (S.second_disc _ (S.rad_mem 5 ((S.rad 5).q z))).symm

theorem broad_diag_other (z) : S.widePath z =
    S.broadMap false ((S.rad 5).leftAxis ((S.rad 5).q z)) := by
  rw [S.wide_point]
  change _ = (S.broad false).view (triple (E z.val) 1 (E 0))
  rw [E_zero]
  exact (S.broad_live false (S.rad_mem 5 ((S.rad 5).q z)) (E_ne _)
    (x := triple (E z.val) 1 1) (mul_one _) one_ne_zero z.val (S.angle.j * z.val)
    (by simp [panel,Wide.X,first,second]) (by simp [panel,Wide.Y,second])).symm

theorem broad_zero_other (z) : S.firstPath 5 z =
    S.broadMap true ((S.rad 5).leftAxis ((S.rad 5).q z)) := by
  let q := E z.val
  have hq : q ∈ Metric.ball 0 (S.disc 5).r := S.rad_mem _ ((S.rad 5).q z)
  have hn : q ≠ 0 := E_ne _
  let a := triple 1 q 1
  let b := triple q 1 1
  have ha : node a = q := one_mul _
  have hb : node b = q := mul_one _
  have h₁ : node a ∈ Metric.ball 0 (S.disc 5).r := ha.symm ▸ hq
  have h₂ : node b ∈ Metric.ball 0 (S.disc 5).r := hb.symm ▸ hq
  rw [S.broad_zero]
  change (S.broad false).view (triple 1 q (E 0)) = (S.broad true).view (triple q 1 (E 0))
  rw [E_zero,(S.broad false).onLive a ⟨h₁,one_ne_zero⟩ (show node a ≠ 0 by rwa [ha]),
    (S.broad true).onLive b ⟨h₂,one_ne_zero⟩ (show node b ≠ 0 by rwa [hb])]
  apply congrArg S.embed
  change S.angle.torus (S.disc 5) (panel false a) = S.angle.torus (S.disc 5) (panel true b)
  rw [show panel false a = triple q 1 1 by simp [panel,a,node],
    show panel true b = triple q q q by simp [panel,b,node]]
  apply (S.angle.torus_eq (S.disc 5) (x := triple q 1 1) (y := triple q q q)
    hq hn one_ne_zero one_ne_zero rfl hn hn).mpr
  exact ⟨0,by constructor <;> decide,0,1,by simp [Angle.A,Angle.B,phase]⟩

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.smoothMap_local
#print axioms S3xS3.Analysis.Six.thinMap_local
#print axioms S3xS3.Analysis.Six.broadMap_local
#print axioms S3xS3.Analysis.Six.thin_left
#print axioms S3xS3.Analysis.Six.broad_zero_other
