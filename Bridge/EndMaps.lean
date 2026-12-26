module
public import ModelLifts

/-! Explicit parametrizations of the attached charts and the six zero discs. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open Wide

namespace Six
variable (S : Six)

/-- The maps of the actual charts, retaining their agreement with the core. -/
structure Display (P : Patch S.Regular) where
  view : ComplexModel → S.Model
  homeo : IsLocalHomeomorphOn view P.domain
  onLive : ∀ x ∈ P.domain, x ∈ P.live → view x = S.embed (P.param x)

def showEnd {e} (F : S.Filling e) (hF : S.fills e = F) (i : F.I) :
    S.Display (F.chart i).P := by
  subst F
  exact ⟨S.glue.param (some ⟨e,i⟩),S.glue.param_local _, fun x hx hl =>
    (S.embed_param (i := some ⟨e,i⟩) hx hl).symm⟩

def disc (j : Fin 6) := (S.exists_disc j).some
def angle := (angle_exists S).some
def ordinary := S.exists_ordinary.some

def thin (i : Fin 5) : S.Display (S.disc i.castSucc).nodal :=
  S.showEnd ((S.disc i.castSucc).simpleFill (by simp [width]))
    (by simp only [fills,cuspFill,Fin.lastCases_castSucc,disc]) ()

def broad (i : Bool) : S.Display (S.angle.patch (S.disc 5) i) :=
  S.showEnd ((S.disc 5).wideFill S.angle) (by
    change S.cuspFill (Fin.last 5) = _
    simp only [cuspFill,Fin.lastCases_last,disc,angle]) i

def central : S.Display S.ordinary.patch :=
  S.showEnd S.ordinary.fill rfl ()

theorem thin_live (i : Fin 5) {q : ℂ} (hq : q ∈ Metric.ball 0 (S.disc i.castSucc).r)
    (hn : q ≠ 0) (z w : ℂ) :
    (S.thin i).view (triple (E w) (q / E w) z) =
      S.embed ((S.disc i.castSucc).point q (z,w)) := by
  let D := S.disc i.castSucc
  let x := triple (E w) (q / E w) z
  have he : node x = q := mul_div_cancel₀ _ (E_ne _)
  rw [(S.thin i).onLive x (show node x ∈ Metric.ball 0 D.r by rwa [he])
    (show node x ≠ 0 by rwa [he])]
  apply congrArg S.embed
  change D.point (node x) (z,Analysis.L (E w)) = D.point q (z,w)
  rw [he]
  apply (D.point_eq hq hn hq hn _ _).mpr
  rw [period_mul_iff]
  exact ⟨rfl,0,0,0,by simp,by simp [E_L (E_ne _)]⟩

theorem broad_live (i : Bool) {q : ℂ} (hq : q ∈ Metric.ball 0 (S.disc 5).r)
    (hn : q ≠ 0) {x : ComplexModel} (hx : node x = q) (hz : x 2 ≠ 0) (z w : ℂ)
    (ha : panel i x 1 = Wide.X S.angle.j z w) (hb : panel i x 2 = Wide.Y S.angle.j z w) :
    (S.broad i).view x = S.embed ((S.disc 5).point q (z,w)) := by
  rw [(S.broad i).onLive x ⟨show node x ∈ Metric.ball 0 (S.disc 5).r by rwa [hx],hz⟩ (show node x ≠ 0 by rwa [hx])]
  apply congrArg S.embed
  have he : panel i x = S.angle.encode (triple q z w) :=
    triple_ext ((panel_base i x).trans hx) ha hb
  change S.angle.torus (S.disc 5) (panel i x) = _
  rw [he]
  exact (S.angle.torus_encode (S.disc 5) (x := triple q z w) hq hn).symm


/-- The zero section in the punctured disc extends through the same
component as the first wide chart. -/
theorem zero_disc (j : Fin 6) :
    ∃ F : ℂ → S.Model, (∀ q ∈ Metric.ball (0 : ℂ) (S.disc j).r, ContinuousAt F q) ∧
      ∀ q ∈ Metric.ball (0 : ℂ) (S.disc j).r, q ≠ 0 → F q = S.embed ((S.disc j).point q 0) := by
  cases j using Fin.lastCases with
  | last =>
    refine ⟨fun q => (S.broad false).view (triple 1 q 1),?_,?_⟩
    · intro q hq
      have hd : triple 1 q 1 ∈ (S.angle.patch (S.disc 5) false).domain :=
        ⟨show node (triple 1 q 1) ∈ Metric.ball 0 (S.disc 5).r by simpa [node] using hq,
          one_ne_zero⟩
      exact ((S.broad false).homeo.continuousAt hd).comp (f := fun t => triple 1 t 1)
        (triple_cont continuous_const continuous_id continuous_const).continuousAt
    · intro q hq hn
      exact S.broad_live false hq hn (x := triple 1 q 1) (one_mul _) one_ne_zero 0 0
        (by simp [panel,Wide.X,first,second]) (by simp [panel,Wide.Y,second])
  | cast i =>
    refine ⟨fun q => (S.thin i).view (triple 1 q 0),?_,?_⟩
    · intro q hq
      have hd : triple 1 q 0 ∈ (S.disc i.castSucc).nodal.domain :=
        show node (triple 1 q 0) ∈ Metric.ball 0 (S.disc i.castSucc).r by simpa [node] using hq
      exact ((S.thin i).homeo.continuousAt hd).comp (f := fun t => triple 1 t 0)
        (triple_cont continuous_const continuous_id continuous_const).continuousAt
    · intro q hq hn
      have h := S.thin_live i hq hn 0 0
      rw [E_zero,div_one] at h
      exact h

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.thin_live
#print axioms S3xS3.Analysis.Six.broad_live
#print axioms S3xS3.Analysis.Six.zero_disc
