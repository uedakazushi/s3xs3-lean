module
public import CrossBasis
public import EightDiscs

/-! Recognition of the regular locus and an elimination principle for boundary points. -/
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

theorem param_mem {i : S.ChartIndex} {x} (hx : x ∈ (S.piece i).domain) :
    S.glue.param i x ∈ S.openPart ↔ x ∈ (S.piece i).live := by
  constructor
  · rintro ⟨⟨y,hy⟩,he⟩
    obtain ⟨p,hp,rfl⟩ := S.uniform_surj y
    have hp' : p ∈ S.interiorSet := ⟨hp,hy⟩
    change S.embed (S.uniform p) = _ at he
    rw [S.embed_uniform hp'] at he
    exact (S.location i).live_left S.bulk hx hp' ((S.glue.param_eq hx hp').mp he.symm) trivial
  · exact fun hl ↦ ⟨⟨_,(S.location i).nonzero _ hx hl⟩,S.embed_param hx hl⟩

theorem showEnd_mem {e} (F : S.Filling e) (hF : S.fills e = F) (i : F.I) {x}
    (hx : x ∈ (F.chart i).P.domain) :
    (S.showEnd F hF i).view x ∈ S.openPart ↔ x ∈ (F.chart i).P.live := by
  subst F
  exact S.param_mem (i := some ⟨e,i⟩) hx

theorem thin_mem (i : Fin 5) {x} (hx : node x ∈ Metric.ball 0 (S.disc i.castSucc).r) :
    (S.thin i).view x ∈ S.openPart ↔ node x ≠ 0 := by
  unfold thin
  exact S.showEnd_mem _ _ _ hx

theorem broad_mem (i : Bool) {x} (hx : node x ∈ Metric.ball 0 (S.disc 5).r) (hz : x 2 ≠ 0) :
    (S.broad i).view x ∈ S.openPart ↔ node x ≠ 0 := by
  unfold broad
  exact S.showEnd_mem _ _ _ ⟨hx,hz⟩

theorem central_mem {x} (hx : x 0 ∈ S.ordinary.dom) :
    S.central.view x ∈ S.openPart ↔ x 0 ≠ 0 := by
  unfold central
  exact S.showEnd_mem _ _ _ hx

def adaptedFilling {e : EndIndex} (F : S.Filling e) : Prop := ∀ i, Adapted (F.chart i).P.live

theorem piece_adapted (i : S.ChartIndex) : Adapted (S.piece i).live := by
  cases i with
  | none => exact fun _ ↦ adapted_ball (P := univ) univ_mem
  | some k =>
    suffices ∀ e, S.adaptedFilling (S.fills e) from this k.1 k.2
    intro e
    cases e with
    | none => exact fun _ ↦ adapted_smooth
    | some j =>
      cases j using Fin.lastCases with
      | last =>
        simp only [fills,cuspFill,Fin.lastCases_last]
        exact fun _ ↦ adapted_cross
      | cast i =>
        simp only [fills,cuspFill,Fin.lastCases_castSucc]
        exact fun _ ↦ adapted_cross

theorem adapted : Adapted S.openPart := by
  intro y
  obtain ⟨i,x,hx,rfl⟩ := S.glue.param_cover y
  exact (S.piece_adapted i x).map (S.glue.param_local i) (S.piece i).isOpen hx
    (fun _ hz ↦ S.param_mem hz)

theorem model_cases {P : S.Model → Prop} (h₀ : ∀ y ∈ S.openPart, P y)
    (hm : ∀ x : ComplexModel, x 0 = 0 → P (S.central.view x))
    (ht : ∀ i x, node x = 0 → P ((S.thin i).view x))
    (hw : ∀ i x, node x = 0 → x 2 ≠ 0 → P ((S.broad i).view x))
    (y) : P y := by
  classical
  obtain ⟨i,x,hx,rfl⟩ := S.glue.param_cover y
  by_cases hl : x ∈ (S.piece i).live
  · exact h₀ _ ((S.param_mem hx).mpr hl)
  cases i with
  | none => exact (hl trivial).elim
  | some k =>
    have aux (e : EndIndex) : ∃ (F : S.Filling e) (hF : S.fills e = F),
        ∀ i, x ∈ (F.chart i).P.domain → x ∉ (F.chart i).P.live →
          P ((S.showEnd F hF i).view x) := by
      cases e with
      | none => exact ⟨S.ordinary.fill,rfl,fun _ _ h ↦ hm _ (not_ne_iff.mp h)⟩
      | some j =>
        cases j using Fin.lastCases with
        | last =>
          refine ⟨(S.disc 5).wideFill S.angle,
            by simp only [fills,cuspFill,Fin.lastCases_last,disc,angle],?_⟩
          exact fun i h h' ↦ hw i x (not_ne_iff.mp h') h.2
        | cast i =>
          refine ⟨(S.disc i.castSucc).simpleFill (by simp [width]),
            by simp only [fills,cuspFill,Fin.lastCases_castSucc,disc],?_⟩
          exact fun _ _ h ↦ ht i x (not_ne_iff.mp h)
    obtain ⟨F,rfl,h⟩ := aux k.1
    exact h k.2 hx hl

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.param_mem
#print axioms S3xS3.Analysis.Six.thin_mem
#print axioms S3xS3.Analysis.Six.broad_mem
#print axioms S3xS3.Analysis.Six.central_mem
#print axioms S3xS3.Analysis.Six.adapted
#print axioms S3xS3.Analysis.Six.model_cases
