module
public import EulerOpen
public import Mathlib.Analysis.Complex.Convex

/-! An open-cover induction for finite punctures of the complex plane. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.StandardTorusHomology
open Set Filter ContinuousMap
open scoped Topology ContinuousMap

namespace PlaneCuts
variable {P : Set ℂ → Prop}

/-- An assertion passed to unions by the Mayer–Vietoris rule for value zero. -/
def Additive (P : Set ℂ → Prop) : Prop :=
  ∀ V W, IsOpen V → IsOpen W → P V → P W → P (V ∩ W) → P (V ∪ W)

theorem finite_cover (hP : Additive P) (h₀ : P ∅) {ι : Type} (s : Finset ι)
    (f : ι → Set ℂ) (ho : ∀ i, IsOpen (f i)) (hc : ∀ i, Convex ℝ (f i))
    (U : Set ℂ) (hu : IsOpen U) (hg : Convex ℝ U)
    (h : ∀ V, IsOpen V → Convex ℝ V → V ⊆ (⋃ i ∈ s, f i) ∩ U → P V) :
    P ((⋃ i ∈ s, f i) ∩ U) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simpa using h₀
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert,union_inter_distrib_right] at h ⊢
    refine hP _ _ ((ho i).inter hu)
      ((isOpen_biUnion fun j _ ↦ ho j).inter hu)
      (h _ ((ho i).inter hu) ((hc i).inter hg) subset_union_left)
      (ih U hu hg (fun V hv hv' hv'' ↦ h V hv hv' (hv''.trans subset_union_right))) ?_
    have eq : (f i ∩ U) ∩ ((⋃ j ∈ s, f j) ∩ U) =
        ((⋃ j ∈ s, f j) ∩ (f i ∩ U)) := by grind
    rw [eq]
    exact ih _ ((ho i).inter hu) ((hc i).inter hg)
      (fun V hv hv' hv'' ↦ h V hv hv' (hv''.trans (inter_subset_right.trans subset_union_left)))

theorem punctured (hP : Additive P) (h₀ : P ∅) (x : ℂ) (U : Set ℂ) (hu : IsOpen U)
    (hg : Convex ℝ U) (h : ∀ V, IsOpen V → Convex ℝ V → V ⊆ U \ {x} → P V) :
    P (U \ {x}) := by
  let f : Fin 4 → Set ℂ := ![{z | z.re < x.re},{z | x.re < z.re},
    {z | z.im < x.im},{z | x.im < z.im}]
  have ho : ∀ i, IsOpen (f i) := by
    intro i
    fin_cases i
    · exact isOpen_lt Complex.continuous_re continuous_const
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_lt Complex.continuous_im continuous_const
    · exact isOpen_lt continuous_const Complex.continuous_im
  have hc : ∀ i, Convex ℝ (f i) := by
    intro i
    fin_cases i
    · exact convex_halfSpace_re_lt _
    · exact convex_halfSpace_re_gt _
    · exact convex_halfSpace_im_lt _
    · exact convex_halfSpace_im_gt _
  have he : U \ {x} = (⋃ i ∈ (Finset.univ : Finset (Fin 4)), f i) ∩ U := by
    ext z
    simp [f, Fin.exists_fin_succ,Complex.ext_iff]
    grind
  rw [he] at h ⊢
  exact finite_cover hP h₀ _ f ho hc U hu hg h

theorem remove (hP : Additive P) {K : Set ℂ} (hk : K.Finite)
    (U : Set ℂ) (hu : IsOpen U) (hg : Convex ℝ U)
    (h : ∀ V, IsOpen V → Convex ℝ V → V ⊆ U \ K → P V) : P (U \ K) := by
  induction K, hk using Set.Finite.induction_on generalizing U with
  | empty =>
    simp only [sdiff_empty] at h ⊢
    exact h _ hu hg (Subset.rfl)
  | @insert x s hx hs ih =>
    let Q (V : Set ℂ) := P (V \ s)
    have hQ : Additive Q := by
      intro V W hv hw h₁ h₂ h₃
      unfold Q at *
      rw [union_sdiff_distrib]
      apply hP _ _ (hv.sdiff hs.isClosed) (hw.sdiff hs.isClosed) h₁ h₂
      rw [show (V \ s) ∩ (W \ s) = (V ∩ W) \ s by ext; simp; tauto]
      exact h₃
    have he : U \ insert x s = (U \ {x}) \ s := by ext; simp; tauto
    rw [he] at h ⊢
    have h₀ : Q ∅ := by simpa [Q] using h ∅ isOpen_empty convex_empty (empty_subset _)
    apply punctured (P := Q) hQ h₀ x U hu hg
    intro V hv hv' hv''
    exact ih V hv hv' (fun W hw hw' hw'' ↦ h W hw hw'
      (hw''.trans (sdiff_subset_sdiff_left hv'')))

end PlaneCuts


theorem OpenBound.of_embedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [OpenBound Y] {f : X → Y} (hf : Topology.IsOpenEmbedding f) : OpenBound X := by
  constructor
  intro V hV k hk
  let _ := OpenBound.high _ (hf.isOpenMap V hV) k hk
  exact (integralSingularHomologyEquiv k (hf.toIsEmbedding.homeomorphImage V)).injective.subsingleton

theorem Euler.punctured_base {X : Type} [TopologicalSpace X] [OpenBound X]
    {f : X → ℂ} (hf : Continuous f) {K : Set ℂ} (hk : K.Finite) (ha : ∀ x, f x ∉ K)
    (he : ∀ V : Set ℂ, IsOpen V → Convex ℝ V → V.Nonempty → V ⊆ Kᶜ →
      Nonempty ((V × StdTorus 4) ≃ₜ (f ⁻¹' V))) : Euler X 0 := by
  let P := fun V ↦ Euler (f ⁻¹' V) 0
  have hP : PlaneCuts.Additive P := by
    intro V W hv hw h₁ h₂ h₃
    exact Euler.union_zero (hv.preimage hf) (hw.preimage hf) h₁ h₂ h₃
  suffices P (univ \ K) by
    unfold P at this
    rw [show f ⁻¹' (univ \ K) = univ from eq_univ_of_forall fun x ↦ ⟨trivial, ha x⟩] at this
    exact this.homeo (Homeomorph.Set.univ _)
  apply PlaneCuts.remove hP hk univ isOpen_univ convex_univ
  intro V hv hc hd
  rcases V.eq_empty_or_nonempty with rfl|hne
  · exact Euler.empty ↥(∅ : Set X)
  let _ := hc.contractibleSpace hne
  obtain ⟨e⟩ := he V hv hc hne (fun _ hx ↦ (hd hx).2)
  exact ((Euler.torus 4 (by decide)).prod_left V).homeo e

end S3xS3.Analysis
#print axioms S3xS3.Analysis.PlaneCuts.remove
#print axioms S3xS3.Analysis.OpenBound.of_embedding
#print axioms S3xS3.Analysis.Euler.punctured_base
