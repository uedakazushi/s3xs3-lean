module
public import DiscDefect

/-! Simultaneous matching of the two-cochain primitive on all eight transverse discs. -/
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

def firstPath (i : Fin 6) := S.marked.comp (S.zeroMark.comp (S.above i))

def wideTrace := (S.cuspLift 5).comp ((S.rad 5).spine S.secondShift)
def midTrace := S.midLift.comp (S.mid.spine S.midShift)
def widePath := S.marked.comp S.wideTrace
def midPath := S.marked.comp S.midTrace

theorem first_point (i z) :
    S.firstPath i z = S.embed ((S.disc i).point (E z.val) 0) := by
  have h := S.cuspMap_eq i (z,0)
  change S.embed (S.raw (S.above i z).val (ungauge i (S.height i z) 0)) = _ at h
  rw [show ungauge i (S.height i z) 0 = 0 by simp [ungauge]] at h
  exact h

theorem wide_point (z) :
    S.widePath z = S.embed ((S.disc 5).point (E z.val) (diagonal S.angle.j z.val)) :=
  S.cuspMap_eq 5 (z,S.secondShift z)

theorem mid_point (z) :
    S.midPath z = S.central.view (triple (E z.val) 0 0) := by
  have h : triple (E z.val) 0 0 ∈ S.ordinary.patch.domain := z.property
  rw [S.central.onLive _ h (E_ne _)]
  exact congrArg S.embed (S.ordinary.lifted_eq z.property)

theorem wide_wind (z) : S.wideTrace ((S.rad 5).wind z) =
    S.advance (e₁ + S.angle.j • v₆) (S.act (gen 5) (S.wideTrace z)) := by
  let R := S.rad 5
  let v := e₁ + S.angle.j • v₆
  have hv : d 5 ⬝ᵥ v = 0 := by simp [v,d,e₁,v₆,dotProduct,Fin.sum_univ_four]
  let x := R.spine S.secondShift z
  have he : R.spine S.secondShift (R.wind z) = R.vert (S.fixedPeriod 5 v) (R.turn x) := by
    change (R.wind z,S.secondShift (R.wind z)) =
      (R.wind z,S.secondShift z + S.fixedPeriod 5 v (R.q (R.wind z)))
    rw [R.q_wind]
    exact Prod.ext rfl (S.shift_jump z)
  change S.cuspLift 5 (R.spine S.secondShift (R.wind z)) = _
  rw [he,S.cuspLift_vert _ _ hv,S.cuspLift_turn]
  rfl

theorem mid_wind (z) : S.midTrace (S.mid.wind z) = S.advance e₂ (S.act 1 (S.midTrace z)) := by
  let x := S.mid.spine S.midShift z
  have he : S.mid.spine S.midShift (S.mid.wind z) = S.mid.vert (S.midPeriod e₂) (S.mid.turn x) := by
    change (S.mid.wind z,S.midShift (S.mid.wind z)) =
      (S.mid.wind z,S.midShift z + S.midPeriod e₂ (S.mid.q (S.mid.wind z)))
    rw [S.mid.q_wind]
    exact Prod.ext rfl (S.mid_jump z)
  rw [S.act_one]
  change S.midLift (S.mid.spine S.midShift (S.mid.wind z)) = _
  rw [he,S.midLift_vert,S.midLift_turn]
  rfl

def compatibleEdge (ω : Two S.Model G) (b : One S.Model G) : Prop :=
  (∀ σ : C(SphereSixComplex.StandardCircleHomologyLiftDegree.simplex 2,S.Model), (∀ t, σ t ∈ S.openPart) → δ b σ = ω σ) ∧
  (∀ i, (S.rad i).Matches ω b (S.firstPath i)) ∧
  (S.rad 5).Matches ω b S.widePath ∧ S.mid.Matches ω b S.midPath

namespace RadialPrimitive.Splitting
variable {S} {ω : Two S.Model G} {P : S.RadialPrimitive ω} (K : P.Splitting)

theorem first_match (hK : K.Equivariant) (i : Fin 6) :
    (S.rad i).Matches ω K.baseEdge (S.firstPath i) := by
  let f : C((S.rad i).disk,ℂ) := ⟨fun q ↦ (S.disc i).φ q.val,
    continuous_iff_continuousAt.mpr fun q ↦
      ((S.disc i).hol _ (S.rad_mem i q)).1.continuousAt.comp continuous_subtype_val.continuousAt⟩
  have he : f.comp (S.rad i).q = S.toPlane.comp (S.above i) := by
    apply ContinuousMap.ext
    intro z
    change (S.disc i).φ (E z.val) = S.baseT (S.raw (S.above i z).val 0)
    have h := (((S.disc i).formula _ (S.height_mem i z)).2.1 0).1
    rw [S.height_nome,collar,show ungauge i (S.height i z) 0 = 0 by simp [ungauge]] at h
    exact h.symm
  refine ⟨S.sectionMap.comp f, pull f P.plane, ?_, P.origin.pull _,?_⟩
  · apply ContinuousMap.ext
    intro z
    change S.zeroSection ((f.comp (S.rad i).q) z) = _
    rw [he]
    exact S.zeroSection_raw _ (S.above i z).property
  · change pull (f.comp (S.rad i).q) P.plane =
      pull (S.above i) (pull S.zeroMark (pull S.marked K.baseEdge))
    rw [he,K.baseEdge_pull hK,K.corrected_zero]
    rfl

def vertical (k l : G) : Vec 4 →+ G :=
  AddMonoidHom.mk' (fun v ↦ v 2 • k + v 3 • l) (by
    intro v w
    simp only [Pi.add_apply,add_smul]
    abel)

theorem vertical_eq (hK : K.Equivariant) (k l : G) :
    (K.subtract (vertical k l)).Equivariant := by
  apply of_generators
  intro i v x
  have h : vertical k l (B i *ᵥ v) = vertical k l v := by
    rw [B,add_mulVec,one_mulVec,vecMulVec_mulVec]
    simp [vertical]
    rfl
  change K.a _ _ + -vertical k l _ = K.a _ _ + -vertical k l _
  rw [h,hK (gen i) v _ (S.act_advance i v)]

end RadialPrimitive.Splitting

theorem compatible_edge {ω : Two S.Model G} (hω : Solvable ω) :
    ∃ b, S.compatibleEdge ω b := by
  obtain ⟨P⟩ := S.radial_primitive hω
  obtain ⟨K,hK⟩ := RadialPrimitive.Splitting.equivariant_exists P hω
  have hc : (S.rad 5).Caps (S.cuspMap 5) S.secondShift := S.broad_caps true
  obtain ⟨k,hk⟩ := K.disc_error hω hK S.wide_wind hc.spine
  obtain ⟨l,hl⟩ := K.disc_error hω hK S.mid_wind S.mid_caps.spine
  let r := RadialPrimitive.Splitting.vertical k l
  have hr := K.vertical_eq hK k l
  exact ⟨(K.subtract r).baseEdge,(K.subtract r).baseEdge_eq hr,
    (K.subtract r).first_match hr,hk r hr (by simp [r,RadialPrimitive.Splitting.vertical,e₁,v₆]),
    hl r hr (by simp [r,RadialPrimitive.Splitting.vertical,e₂])⟩

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.wide_wind
#print axioms S3xS3.Analysis.Six.mid_wind
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.first_match
#print axioms S3xS3.Analysis.Six.compatible_edge
