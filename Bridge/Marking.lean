module
public import CuspCoordinates
public import S3xS3.Decagon.Rigidity

/-! Simultaneous marking of the two modular permutations, including the
analytic charts at all six ends. -/

@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Decagon.Dessin UpperHalfPlane SphereSixComplex.Periods

/-- The labels of the finite poles depend on the common conjugacy. -/
structure Marking where
  e : Dart ≃ Sheet
  rotation : ∀ i, e (rot i) = Sheet.rot (e i)
  pair : ∀ i, e (mate i) = Sheet.mate (e i)
  labels : Equiv.Perm (Fin 5)
  narrow : ∀ i, (e (fixed i)).Chart 1 (Sheet.poles (labels i)).val⁻¹
  broad : ∀ i, (e (wide i)).Chart 19 0

namespace Marking

private theorem simultaneous : ∃ e : Dart ≃ Sheet,
    (∀ i, e (rot i) = Sheet.rot (e i)) ∧ (∀ i, e (mate i) = Sheet.mate (e i)) := by
  obtain ⟨f,hi,hf,-⟩ := Sheet.five_fixed
  let P : Pattern Sheet :=
    { r := Sheet.rot, m := Sheet.mate, rotation := Sheet.rotations, pair := Sheet.pairs,
      card := Sheet.card, f := f, inj := hi, cusp := hf
      reaches := by
        rintro U hR hM ⟨a,ha⟩ b
        have hr (x) : (Sheet.rot x ∈ U) = (x ∈ U) := by
          exact propext ⟨fun h => (Sheet.rotations x).1 ▸ hR (hR h),fun h => hR h⟩
        have hm (x) : (Sheet.mate x ∈ U) = (x ∈ U) := by
          exact propext ⟨fun h => (Sheet.pairs x).1 ▸ hM h,fun h => hM h⟩
        exact (Sheet.connected (· ∈ U) hr hm a b).mp ha }
  exact P.simultaneous

theorem fixed_iff (i : Dart) : turn i = i ↔ ∃ a, fixed a = i := by
  constructor
  · intro h
    rcases all_darts i with ⟨a,rfl⟩|ha
    · rw [nineteen] at h
      exact ((by decide +kernel : ∀ a : Fin 19, a+1 ≠ a) a (distinct.1 _ _ h)).elim
    exact ha
  · rintro ⟨a,rfl⟩
    exact five a

private theorem label_poles (e : Dart ≃ Sheet)
    (ht : ∀ i, e (turn i) = Sheet.rot (Sheet.mate (e i))) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, (e (fixed i)).Chart 1 (Sheet.poles (σ i)).val⁻¹ := by
  obtain ⟨f,hi,hf,hc⟩ := Sheet.five_fixed
  have h (k : Fin 5) : ∃ i, e (fixed i) = f k := by
    have he : turn (e.symm (f k)) = e.symm (f k) := by
      apply e.injective
      rw [ht,e.apply_symm_apply,hf]
    obtain ⟨i,h'⟩ := (fixed_iff _).mp he
    exact ⟨i,by rw [h',e.apply_symm_apply]⟩
  choose σ hσ using h
  have hinj : Function.Injective σ := by
    intro i k he
    apply hi
    rw [← hσ,he,hσ]
  let s := Equiv.ofBijective σ ⟨hinj,Finite.surjective_of_injective hinj⟩
  refine ⟨s.symm,fun i => ?_⟩
  have he := hσ (s.symm i)
  change e (fixed (s (s.symm i))) = _ at he
  rw [s.apply_symm_apply] at he
  rw [he]
  exact hc _

private theorem chart_turn {F : Sheet} :
    (Sheet.rot (Sheet.mate F)).Chart 19 0 ↔ F.Chart 19 0 := by
  rw [Sheet.turn]
  constructor
  · intro h
    simpa only [zpow_one,← Sheet.act_mul,inv_mul_cancel,Sheet.act_one] using h.translate 1
  · intro h
    simpa using h.translate (-1)

private theorem wide_const (e : Dart ≃ Sheet)
    (ht : ∀ i, e (turn i) = Sheet.rot (Sheet.mate (e i))) (i : Fin 19) :
    (e (wide i)).Chart 19 0 ↔ (e (wide 0)).Chart 19 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [show k.succ = k.castSucc + 1 from
      (by decide +kernel : ∀ j : Fin 18, j.succ = j.castSucc + 1) k,← nineteen,ht,chart_turn]
    exact ih

theorem exists_marking : Nonempty Marking := by
  obtain ⟨e,hr,hm⟩ := simultaneous
  have ht (i) : e (turn i) = Sheet.rot (Sheet.mate (e i)) := by rw [turn,hr,hm]
  obtain ⟨σ,hσ⟩ := label_poles e ht
  obtain ⟨F,hF⟩ := Sheet.chart_wide
  obtain ⟨i,rfl⟩ := e.surjective F
  refine ⟨e,hr,hm,σ,hσ,fun k => (wide_const e ht k).mpr ?_⟩
  rcases all_darts i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (wide_const e ht j).mp hF
  · exact (inv_ne_zero (Sheet.pole_ne (σ j))
      (tendsto_nhds_unique ((hσ j).limit one_pos) (hF.limit (by decide)))).elim

variable (M : Marking)

theorem move (i : Dart) : M.e (turn i) = (M.e i).act ModularGroup.T⁻¹ := by
  rw [turn,M.rotation,M.pair,Sheet.turn]

/-- Mark the actual 24 points in any regular fibre by the same darts. -/
def fibre (z : ℍ) (hz : normalizedModularJCoordinate z ∈ Decagon.Belyi.regular) :
    Dart ≃ (Decagon.Belyi.J ⁻¹' {normalizedModularJCoordinate z}) :=
  M.e.trans (Sheet.atRegular z hz)

theorem fibre_apply (z : ℍ) (hz : normalizedModularJCoordinate z ∈ Decagon.Belyi.regular)
    (i : Dart) : (M.fibre z hz i).val = (M.e i).x z := rfl

end Marking
end S3xS3.Analysis

#print axioms S3xS3.Analysis.Marking.exists_marking
#print axioms S3xS3.Analysis.Marking.fibre
