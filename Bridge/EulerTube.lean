module
public import PlaneCuts
public import ShrinkTube
public import Mathlib.Topology.EMetricSpace.Paracompact
public import SphereSixComplex.Prerequisites.Topology.SingularHomology.ComplexUnits

/-! Mayer–Vietoris when adjoining a stratum with complex normal slices. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.StandardTorusHomology
open Set Filter ContinuousMap
open scoped Topology ContinuousMap

namespace Euler

def punctureCircle : UnitAddCircle ≃ₕ {z : ℂ // z ≠ 0} :=
  ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toHomotopyEquiv.trans
    Complex.unitsHomotopyEquivCircle.symm).trans unitsHomeomorphNeZero.toHomotopyEquiv

theorem puncture : Euler {z : ℂ // z ≠ 0} 0 :=
  ((torus 1 (by decide)).homeo (Homeomorph.funUnique (Fin 1) UnitAddCircle)).homotopy
    punctureCircle

theorem prod_set {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {a : ℤ} (h : Euler (s × t) a) : Euler (s ×ˢ t) a :=
  h.homeo (Homeomorph.Set.prod s t).symm

theorem cylinder {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] {t : Set Y} {a : ℤ} (h : Euler t a) :
    Euler {p : X × Y | p.2 ∈ t} a := by
  have e : {p : X × Y | p.2 ∈ t} = univ ×ˢ t := by ext; simp
  rw [e]
  exact prod_set ((h.prod_left X).homeo ((Homeomorph.Set.univ X).symm.prodCongr (.refl _)))

end Euler

/-- The link has Euler characteristic zero, also with a contractible factor. -/
class EvenNormal (E : Type) [NormedAddCommGroup E] : Prop where
  punctured : ∀ (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] [OpenBound (Y × E)],
    Euler {p : Y × E | p.2 ≠ 0} 0

instance : EvenNormal ℂ where
  punctured _ := Euler.cylinder (t := {z : ℂ | z ≠ 0}) Euler.puncture

instance : EvenNormal (ℂ × ℂ) where
  punctured Y := by
    intro _ _ _
    let s := {z : ℂ | z ≠ 0}
    let V : Set (Y × ℂ × ℂ) := {p | p.2 ∈ s ×ˢ univ}
    let W : Set (Y × ℂ × ℂ) := {p | p.2 ∈ univ ×ˢ s}
    have h : IsOpen s := isOpen_ne_fun continuous_id continuous_const
    have hV : IsOpen V := (h.prod isOpen_univ).preimage continuous_snd
    have hW : IsOpen W := (isOpen_univ.prod h).preimage continuous_snd
    have he : {p : Y × ℂ × ℂ | p.2 ≠ 0} = V ∪ W := by
      ext ⟨y,z,w⟩
      simp [V,W,s,Prod.ext_iff,imp_iff_not_or]
    have hi : V ∩ W = {p : Y × ℂ × ℂ | p.2 ∈ s ×ˢ s} := by ext; simp [V,W]
    rw [he]
    refine Euler.union_zero hV hW (Euler.cylinder (t := s ×ˢ univ) (Euler.prod_set ?_))
      (Euler.cylinder (t := univ ×ˢ s) (Euler.prod_set ?_)) ?_
    · exact (Euler.puncture.prod_right ℂ).homeo
        ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ ℂ).symm)
    · exact (Euler.puncture.prod_left ℂ).homeo
        ((Homeomorph.Set.univ ℂ).symm.prodCongr (.refl _))
    · rw [hi]
      exact Euler.cylinder (Euler.prod_set (((Euler.torus 2 (by decide)).homeo
        Homeomorph.finTwoArrow).homotopy (Euler.punctureCircle.prodCongr Euler.punctureCircle)))


namespace NormalChart
open Topology
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] {P : Set X} {b : Y → X}

/-- A chart along the possibly multiply covered stratum, with complement `P`. -/
def Along (P : Set X) (b : Y → X) (E : Type) [NormedAddCommGroup E] : Prop :=
  ∃ (f : Y × E → X) (D : Set (Y × E)), IsOpen D ∧ (∀ y, (y,0) ∈ D) ∧
    IsLocalHomeomorphOn f D ∧ base f = b ∧ ∀ p ∈ D, f p ∈ P ↔ p.2 ≠ 0

theorem Along.avoid (h : Along P b E) (y) : b y ∉ P := by
  obtain ⟨f,D,_,hz,_,rfl,hP⟩ := h
  exact fun he ↦ (hP _ (hz y)).mp he rfl

theorem Along.enlarge {Q : Set X} (h : Along P b E) (hsub : P ⊆ Q)
    (hd : ∀ y, b y ∉ Q) : Along Q b E := by
  obtain ⟨f,D,ho,hz,hf,rfl,hP⟩ := h
  refine ⟨f,D,ho,hz,hf,rfl,fun p hp ↦ ⟨?_,fun hn ↦ hsub ((hP p hp).mpr hn)⟩⟩
  rintro he hn
  exact hd p.1 (by simpa [base,← hn] using he)

theorem Along.restrict {Z : Type} [TopologicalSpace Z] {i : Z → Y} (h : Along P b E)
    (hi : IsOpenEmbedding i) : Along P (b ∘ i) E := by
  obtain ⟨f,D,ho,hz,hf,rfl,hP⟩ := h
  let j := Prod.map i (id : E → E)
  have hj : IsOpenEmbedding j := hi.prodMap (Homeomorph.refl E).isOpenEmbedding
  exact ⟨f ∘ j,j ⁻¹' D,ho.preimage hj.continuous,fun z ↦ hz (i z),
    hf.comp hj.isLocalHomeomorph.isLocalHomeomorphOn (fun _ hp ↦ hp),rfl,
    fun p hp ↦ hP (j p) hp⟩

theorem embedding {f : Y × E → X} {D : Set (Y × E)} (ho : IsOpen D)
    (h₀ : ∀ y, (y,0) ∈ D) (hf : IsLocalHomeomorphOn f D)
    (hP : ∀ p ∈ D, f p ∈ P ↔ p.2 ≠ 0) (hi : Function.Injective (base f)) :
    IsEmbedding (base f) := by
  refine ⟨isInducing_iff_nhds.mpr fun y ↦ le_antisymm (map_le_iff_le_comap.mp ?_) ?_,hi⟩
  · exact (hf.continuousAt (h₀ y)).comp (f := fun a ↦ (a,0))
      (continuous_id.prodMk continuous_const).continuousAt
  · intro s hs
    refine mem_comap.mpr ⟨f '' (D ∩ Prod.fst ⁻¹' s),?_,?_⟩
    · change _ ∈ 𝓝 (f (y,0))
      rw [← hf.map_nhds_eq (h₀ y)]
      exact image_mem_map (inter_mem (ho.mem_nhds (h₀ y)) (continuous_fst.continuousAt hs))
    · rintro z ⟨⟨a,e⟩,⟨hd,ha⟩,he⟩
      have hz : e = 0 := by
        by_contra hn
        exact (hP _ (h₀ z)).mp (show base f z ∈ P by rw [← he]; exact (hP _ hd).mpr hn) rfl
      subst e
      exact (hi he : a = z) ▸ (ha : a ∈ s)

theorem Along.add [NormedSpace ℝ E] [EvenNormal E] [TopologicalSpace.MetrizableSpace X]
    [OpenBound X] [TopologicalSpace.MetrizableSpace Y] [ContractibleSpace Y]
    (h : Along P b E) (hi : Function.Injective b) (hp : IsOpen P) (he : Euler P 0) :
    IsOpen (P ∪ range b) ∧ Euler (P ∪ range b : Set X) 1 := by
  obtain ⟨f,D,ho,hz,hf,rfl,hP⟩ := h
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨j,hg,hj,h₀,hd⟩ := shrink ho hz hf (embedding ho hz hf hP hi)
  let g := f ∘ j
  have hmem (p : Y × E) : g p ∈ P ↔ p.2 ≠ 0 := by
    rw [show g p = f (j p) from rfl,hP _ (hd p),not_iff_not]
    constructor
    · intro ha
      have hb : p = ((j p).1,0) := hj ((show j p = ((j p).1, (0:E)) from Prod.ext rfl ha).trans (h₀ _).symm)
      exact congrArg Prod.snd hb
    · rintro ha
      rw [show p = (p.1,0) from Prod.ext rfl ha,h₀]
  have hu : P ∪ range (base f) = P ∪ range g := by
    apply Subset.antisymm
    · refine union_subset_union_right _ ?_
      rintro _ ⟨y,rfl⟩
      exact ⟨(y,0),by simp [g,h₀,base]⟩
    · refine union_subset subset_union_left ?_
      rintro _ ⟨⟨y,e⟩,rfl⟩
      by_cases h : e = 0
      · subst e
        exact Or.inr ⟨y,by simp [g,h₀,base]⟩
      · exact Or.inl ((hmem _).mpr h)
  have hint : P ∩ range g = g '' {p : Y × E | p.2 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨ha,p,rfl⟩
      exact ⟨p,(hmem _).mp ha,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(hmem _).mpr hp,p,rfl⟩
  let _ := OpenBound.of_embedding hg
  rw [hu]
  refine ⟨hp.union hg.isOpen_range,(Euler.union hp hg.isOpen_range he
    ((Euler.contractible (Y × E)).homeo hg.toIsEmbedding.toHomeomorph) (c := 0) ?_).congr
      (by norm_num)⟩
  rw [hint]
  exact (EvenNormal.punctured (E := E) Y).homeo (hg.toIsEmbedding.homeomorphImage _)

end NormalChart

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Euler.puncture
#print axioms S3xS3.Analysis.NormalChart.embedding
#print axioms S3xS3.Analysis.NormalChart.Along.restrict
#print axioms S3xS3.Analysis.NormalChart.Along.add
