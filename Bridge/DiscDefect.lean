module
public import CorePrimitive

/-! Effect of an integral character on the obstruction around a transverse disc. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

namespace Radius
variable {M G : Type} [TopologicalSpace M] [AddCommGroup G] (R : Radius)

/-- The edge equation has a primitive on the disc agreeing with the given one
on the punctured part when pulled back to the logarithmic cover. -/
def Matches (ω : Two M G) (b : One M G) (p : C(R.logs,M)) : Prop :=
  ∃ (F : C(R.disk,M)) (c : One R.disk G), F.comp R.q = p ∧ Primitive ω F c ∧
    pull R.q c = pull p b

def spine (s : C(R.logs,ℂ × ℂ)) : C(R.logs,R.Cylinder) := (ContinuousMap.id _).prodMk s

theorem Caps.spine {R : Radius} {s : C(R.logs,ℂ × ℂ)} {p : C(R.Cylinder,M)}
    (h : R.Caps p s) : ∃ F : C(R.disk,M), F.comp R.q = p.comp (R.spine s) := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F.comp ((ContinuousMap.id _).prodMk (.const _ 0)),ContinuousMap.ext fun z ↦ ?_⟩
  have he := hF (R.spine s z)
  change F (R.q z,s z - s z) = _ at he
  rw [sub_self] at he
  exact he

theorem increment {a : R.logs → G} {b : One R.logs G} {c : One R.disk G}
    (ha : Cochains.Rel b c R.q a) (hb : pull R.wind b = b) :
    ∃ k, ∀ z, a (R.wind z) - a z = k := by
  have h : Cochains.Rel b c R.q (fun z ↦ a (R.wind z)) := by
    intro p
    have he := ha (R.wind.comp p)
    rw [show R.q.comp (R.wind.comp p) = R.q.comp p from
      ContinuousMap.ext fun t ↦ R.q_wind (p t),
      show b (R.wind.comp p) = b p from congrFun hb p] at he
    exact he
  exact ⟨_,fun z ↦ h.diff ha z (Classical.arbitrary R.logs)⟩

end Radius

namespace Six.RadialPrimitive.Splitting
variable {S : Six} {G : Type} [AddCommGroup G] {ω : Two S.Model G}
  {P : S.RadialPrimitive ω} (K : P.Splitting) {R : Radius}

theorem adjust_turn (hK : K.Equivariant) (r : Vec 4 →+ G) (h' : (K.subtract r).Equivariant)
    {u : C(R.logs,S.Vectors)} {v g} (hu : ∀ z, u (R.wind z) = S.advance v (S.act g (u z)))
    (z) : (K.subtract r).potential (u (R.wind z)) - K.potential (u (R.wind z)) =
      (K.subtract r).potential (u z) - K.potential (u z) - r v := by
  rw [hu,(K.subtract r).potential_advance,K.potential_advance,
    (K.subtract r).potential_act h',K.potential_act hK]
  simp only [subtract]
  abel

theorem disc_error (hω : Solvable ω) (hK : K.Equivariant)
    {u : C(R.logs,S.Vectors)} {v g} (hu : ∀ z, u (R.wind z) = S.advance v (S.act g (u z)))
    (hc : ∃ F : C(R.disk,S.Model), F.comp R.q = S.marked.comp u) :
    ∃ k : G, ∀ r : Vec 4 →+ G, (K.subtract r).Equivariant → r v = k →
      R.Matches ω (K.subtract r).baseEdge (S.marked.comp u) := by
  obtain ⟨F,hF⟩ := hc
  obtain ⟨c,hc⟩ := hω _ F
  have he : (S.marked.comp u).comp R.wind = S.marked.comp u := by
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.comp_apply,hu,S.marked_advance,S.marked_act]
  have h₁ : pull R.wind (pull u K.corrected) = pull u K.corrected := by
    rw [← K.baseEdge_pull hK]
    exact congrArg (fun f ↦ pull f K.baseEdge) he
  obtain ⟨a,ha⟩ := (K.corrected_primitive.pull u).relate hc R.q (DFunLike.congr_fun hF)
  obtain ⟨k,hk⟩ := R.increment ha h₁
  refine ⟨k,?_⟩
  intro r hr hv
  let K' := K.subtract r
  let t (z) := a z + (K'.potential (u z) - K.potential (u z))
  have ht (z) : t (R.wind z) = t z := by
    unfold t K'
    rw [K.adjust_turn hK r hr hu,hv,sub_eq_iff_eq_add.mp (hk z)]
    abel
  obtain ⟨d,hd⟩ := R.through_q t ht
  let D (q : R.disk) := d q.val
  refine ⟨F,c-grad D,hF,hc.adjust _,?_⟩
  change pull R.q (c - grad D) = pull u (pull S.marked K'.baseEdge)
  rw [K'.baseEdge_pull hr]
  funext p
  have h := ha p
  have hd' (z) : D (R.q z) = a z + (K'.potential (u z) - K.potential (u z)) := hd z
  change c (R.q.comp p) - (P.b (u.comp p) - (K.potential (u (p 1)) -
    K.potential (u (p 0)))) = a (p 1) - a (p 0) at h
  change c (R.q.comp p) - (D (R.q (p 1)) - D (R.q (p 0))) =
    P.b (u.comp p) - (K'.potential (u (p 1)) - K'.potential (u (p 0)))
  rw [hd',hd',sub_eq_iff_eq_add.mp h]
  abel

end Six.RadialPrimitive.Splitting

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Radius.increment
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.adjust_turn
#print axioms S3xS3.Analysis.Six.RadialPrimitive.Splitting.disc_error
