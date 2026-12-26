module
public import PeriodCuts
public import BoundaryMaps

/-! The seven disjoint boundary fibres and periodicity at the ordinary value. -/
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

open Stratum

def endSet (e : EndIndex) : Set S.Model :=
  {y | ∃ (i : (S.fills e).I) (x : ComplexModel), x ∈ ((S.fills e).chart i).P.domain ∧
    x ∉ ((S.fills e).chart i).P.live ∧ S.glue.param (some ⟨e,i⟩) x = y}

theorem endSet_eq {e} (F : S.Filling e) (hF : S.fills e = F) :
    S.endSet e = {y | ∃ (i : F.I) (x : ComplexModel), x ∈ (F.chart i).P.domain ∧
      x ∉ (F.chart i).P.live ∧ (S.showEnd F hF i).view x = y} := by
  subst F
  rfl

theorem endSet_disjoint (e) : Disjoint S.openPart (S.endSet e) := by
  apply disjoint_left.mpr
  rintro _ h ⟨i,x,hx,hl,rfl⟩
  exact hl ((S.param_mem (i := some ⟨e,i⟩) hx).mp h)

theorem endSet_pairwise : Pairwise fun e d ↦ Disjoint (S.endSet e) (S.endSet d) := by
  intro e d hne
  apply disjoint_left.mpr
  rintro _ ⟨i,x,hx,hl,rfl⟩ ⟨k,y,hy,hr,he⟩
  have hm := (S.glue.param_eq (i := some ⟨e,i⟩) (j := some ⟨d,k⟩) hx hy).mp he.symm
  let C := (S.fills e).chart i
  let D := (S.fills d).chart k
  have hh := C.match_base D hx hy hm
  rw [C.boundary _ hx hl,D.boundary _ hy hr] at hh
  exact S.centre_disjoint hne hh

theorem endSet_cover : S.openPart ∪ ⋃ e, S.endSet e = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨i,x,hx,rfl⟩ := S.glue.param_cover y
  by_cases hl : x ∈ (S.piece i).live
  · exact Or.inl ((S.param_mem hx).mpr hl)
  cases i with
  | none => exact (hl trivial).elim
  | some k => exact Or.inr (mem_iUnion.mpr ⟨k.1,k.2,x,hx,hl,rfl⟩)

theorem showEnd_eq {e} (F : S.Filling e) (hF : S.fills e = F) (i j : F.I) {x y}
    (hx : x ∈ (F.chart i).P.domain) (hy : y ∈ (F.chart j).P.domain) :
    (S.showEnd F hF i).view x = (S.showEnd F hF j).view y ↔
      (F.chart i).P.Meets (F.chart j).P x y := by
  subst F
  exact S.glue.param_eq (i := some ⟨e,i⟩) (j := some ⟨e,j⟩) hx hy

theorem Display.along {S : Six} {P : Patch S.Regular} (D : S.Display P)
    {Y N : Type} [TopologicalSpace Y] [NormedAddCommGroup N]
    {b : Y → S.Model} {Q : Set S.Model} (f : Y × N → ComplexModel)
    (hf : IsLocalHomeomorph f) (hd : ∀ y, f (y,0) ∈ P.domain)
    (hb : ∀ y, D.view (f (y,0)) = b y)
    (hp : ∀ p, f p ∈ P.domain → (D.view (f p) ∈ Q ↔ p.2 ≠ 0)) :
    NormalChart.Along Q b N :=
  ⟨D.view ∘ f,f ⁻¹' P.domain,P.isOpen.preimage hf.continuous,hd,
    D.homeo.comp hf.isLocalHomeomorphOn (fun _ h ↦ h),funext hb,hp⟩


theorem Ordinary.meets_iff {S : Six} (D : S.Ordinary) {x y}
    (hx : x ∈ D.patch.domain) (hy : y ∈ D.patch.domain) :
    D.patch.Meets D.patch x y ↔ D.plain x = D.plain y := by
  refine ⟨D.meets_plain hx hy,fun he ↦ Patch.Continues.meets ?_ hx⟩
  obtain ⟨g,rfl,hg,he',_⟩ := (D.plain_fits hx).change (D.plain_fits hy) (D.unit hy) he
  refine ⟨g,rfl,hg.continuousAt,?_⟩
  filter_upwards [D.patch.isOpen.eventually_mem hx,
    hg.continuousAt.eventually (D.patch.isOpen.eventually_mem hy),he'] with u hu hv he' hn
  have h' := (D.translated_eq hu hv).mpr he'
  have hh : u 0 = g u 0 := (D.fibre_base hu _).symm.trans
    ((congrArg S.baseX h').trans (D.fibre_base hv _))
  exact ⟨hn,show g u 0 ≠ 0 by rw [← hh]; exact hn,h'⟩

def middle (p : W) := S.central.view (triple 0 p.1 p.2)

theorem middle_eq : S.endSet none = range S.middle := by
  rw [S.endSet_eq S.ordinary.fill rfl]
  ext z
  constructor
  · rintro ⟨⟨⟩,x,_,hl,rfl⟩
    have he : x 0 = 0 := not_ne_iff.mp hl
    refine ⟨(x 1,x 2),?_⟩
    change S.central.view (triple 0 (x 1) (x 2)) = S.central.view x
    rw [← he,triple_e]
  · rintro ⟨p,rfl⟩
    exact ⟨(),triple 0 p.1 p.2,Metric.mem_ball_self S.ordinary.pos,fun h ↦ h rfl,rfl⟩

theorem middle_periodic : Periodic S.middle := by
  have h : (0 : ℂ) ∈ S.ordinary.dom := Metric.mem_ball_self S.ordinary.pos
  have ht := (show 0 < (S.ordinary.ψ 0).im from (S.ordinary.inv _ h).2.2.1).ne'
  let v := periodEquiv ht S.τ_im (S.ordinary.v 0)
  refine ⟨4,v.toLinearEquiv.toLinearMap,by decide,v.injective,?_⟩
  intro x y
  have hp (x : W) : triple 0 x.1 x.2 ∈ S.ordinary.patch.domain := h
  refine (S.showEnd_eq S.ordinary.fill rfl () () (hp x) (hp y)).trans
    ((S.ordinary.meets_iff (hp x) (hp y)).trans ?_)
  change S.ordinary.fibre 0 x = S.ordinary.fibre 0 y ↔ ∃ m : Fin 4 → ℤ,
    y - x = periodEquiv ht S.τ_im (S.ordinary.v 0) (fun i ↦ (m i : ℝ))
  rw [S.ordinary.fibre_eq h,add_comm,← sub_eq_add_neg]
  simp only [integer_period]
  exact exists_congr fun _ ↦ eq_comm

theorem middle_along : NormalChart.Along S.openPart S.middle ℂ := by
  refine S.central.along (fun p : W × ℂ ↦ triple p.2 p.1.1 p.1.2)
    (tripleHomeo.isLocalHomeomorph.comp (Homeomorph.prodComm W ℂ).isLocalHomeomorph)
    (fun _ ↦ Metric.mem_ball_self S.ordinary.pos) (fun _ ↦ rfl) ?_
  exact fun p hp ↦ S.central_mem hp

theorem ordinary_preserves [TopologicalSpace.MetrizableSpace S.Model] [OpenBound S.Model] :
    Preserves S.openPart (S.endSet none) := by
  rw [S.middle_eq]
  exact S.middle_periodic.preserves S.middle_along

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.endSet_pairwise
#print axioms S3xS3.Analysis.Six.endSet_cover
#print axioms S3xS3.Analysis.Six.middle_periodic
#print axioms S3xS3.Analysis.Six.ordinary_preserves
