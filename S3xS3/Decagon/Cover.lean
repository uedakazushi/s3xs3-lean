module
public import S3xS3.Decagon.Belyi
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The ordinary degree-24 covering

We first count the roots of the pencil without multiplicities. We use a
constant-fibre criterion also applicable to the two-dimensional map obtained
by adjoining a scale to the two numerator polynomials.
-/

@[expose] public section
noncomputable section
namespace S3xS3.Decagon.Belyi
open Set Polynomial Topology Filter

section Covering
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {f : E → X} {d : ℕ}

/-- In a neighbourhood of each point of the base, disjoint open neighbourhoods
of the lifts exhaust every fibre, by the constancy of its finite cardinality. -/
theorem closed_of_card (hf : IsOpenMap f) (hd : 0 < d)
    (hc : ∀ x, Nat.card (f ⁻¹' {x}) = d) : IsClosedMap f := by
  classical
  have fin (x) : (f ⁻¹' {x}).Finite :=
    Nat.finite_of_card_ne_zero ((hc x).trans_ne hd.ne')
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V,hV,hdis⟩ := (fin x).t2_separation
  have : Finite (f ⁻¹' {x}) := fin x
  have hU : (⋂ e : f ⁻¹' {x}, f '' (V e ∩ Cᶜ)) ∈ 𝓝 x := by
    apply iInter_mem.mpr
    intro e
    have hne : (e : E) ∉ C := fun h => hx ⟨e,h,e.property⟩
    have h := hf.image_mem_nhds (((hV e).2.inter hC.isOpen_compl).mem_nhds
      ⟨(hV e).1,hne⟩)
    rwa [show f e = x from e.property] at h
  filter_upwards [hU] with y hy
  have H (e : f ⁻¹' {x}) : ∃ u : f ⁻¹' {y}, (u : E) ∈ V e ∩ Cᶜ := by
    obtain ⟨u,hu,he⟩ := mem_iInter.mp hy e
    exact ⟨⟨u,he⟩,hu⟩
  choose u hu using H
  have hi : Function.Injective u := by
    intro i j he
    apply Subtype.ext
    apply hdis.elim i.2 j.2
    rw [Set.not_disjoint_iff]
    exact ⟨u i,(hu i).1,he.symm ▸ (hu j).1⟩
  have : Finite (f ⁻¹' {y}) := fin y
  have hs := (hi.bijective_of_nat_card_le ((hc y).trans (hc x).symm).le).2
  rintro ⟨z,hz,hzy⟩
  obtain ⟨i,hi⟩ := hs ⟨z,hzy⟩
  have h := (hu i).2
  rw [hi] at h
  exact h hz

theorem covering_of_card {s : Set X} (hs : IsOpen s)
    (hf : IsLocalHomeomorphOn f (f ⁻¹' s)) (hd : 0 < d)
    (hc : ∀ x ∈ s, Nat.card (f ⁻¹' {x}) = d) : IsCoveringMapOn f s := by
  have ho : IsOpen (f ⁻¹' s) :=
    isOpen_iff_mem_nhds.mpr fun _ he => (hf.continuousAt he) (hs.mem_nhds he)
  have hval : IsLocalHomeomorph (f ∘ (Subtype.val : (f ⁻¹' s) → E)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hf.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property))
  have hr : IsLocalHomeomorph (s.restrictPreimage f) :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : s → X)) hval
      hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph (hval.continuous.subtype_mk _)
  have hn (x : s) : Nat.card (s.restrictPreimage f ⁻¹' {x}) = d := by
    let e : (s.restrictPreimage f ⁻¹' {x}) ≃ (f ⁻¹' {x.val}) :=
      { toFun := fun z => ⟨z.val.val,congrArg Subtype.val (show s.restrictPreimage f z.val = x from z.2)⟩
        invFun := fun z => ⟨⟨z.val,show f z.val ∈ s by rw [show f z.val = x.val from z.2]; exact x.2⟩,Subtype.ext z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (hc x x.property)
  apply IsCoveringMapOn.of_isCoveringMap_restrictPreimage s hs ho
  intro x
  apply (closed_of_card hr.isOpenMap hd hn).isEvenlyCovered_of_openPartialHomeomorph
    (Nat.finite_of_card_ne_zero ((hn x).trans_ne hd.ne'))
  intro e _
  obtain ⟨φ,hφ,he⟩ := hr e
  exact ⟨φ,hφ,he.symm⟩
end Covering

theorem card_zeroes {p : ℂ[X]} (hp : p ≠ 0) (hn : p.roots.Nodup) :
    Nat.card {z : ℂ | p.eval z = 0} = p.natDegree := by
  classical
  have he : {z : ℂ | p.eval z = 0} = (p.roots.toFinset : Set ℂ) := by
    ext z
    simp [mem_roots hp, IsRoot]
  rw [Nat.card_coe_set_eq, he, ncard_coe_finset, Multiset.toFinset_card_of_nodup hn,
    IsAlgClosed.card_roots_eq_natDegree]

theorem pencil_degree (u : ℂ) : (P - C u * Q).natDegree = 24 :=
  (natDegree_sub_eq_left_of_natDegree_lt
    ((natDegree_C_mul_le u Q).trans_lt (by rw [degree_Q, degree_P]; decide))).trans degree_P

theorem Q_ne_of_pencil {u z : ℂ} (h : (P - C u * Q).eval z = 0) : Q.eval z ≠ 0 := by
  intro hq
  have ha : A.eval z = 0 := by simpa [P,hq] using h
  exact Q_ne (simple_A ha).2.2 hq

theorem pencil_iff {u z : ℂ} (hu : u ≠ 0) : (P - C u * Q).eval z = 0 ↔ J z = u := by
  by_cases hq : Q.eval z = 0
  · exact iff_of_false (fun h => Q_ne_of_pencil h hq) (by simp [J,hq,Ne.symm hu])
  simp only [eval_sub, eval_mul, eval_C, sub_eq_zero, J, div_eq_iff hq]

def regular : Set ℂ := ({0,1} : Set ℂ)ᶜ

theorem regular_iff {u : ℂ} : u ∈ regular ↔ u ≠ 0 ∧ u ≠ 1 := by
  simp [regular]

theorem regular_open : IsOpen regular := ((Set.finite_singleton _).insert _).isClosed.isOpen_compl

theorem regular_point {z : ℂ} (h : J z ∈ regular) :
    D.eval z ≠ 0 ∧ deriv J z ≠ 0 := by
  obtain ⟨h0,h1⟩ := regular_iff.mp h
  have hd : D.eval z ≠ 0 := by
    intro he
    simp [J,Q,he] at h0
  exact ⟨hd, fun he => h1 (((critical_values hd).mp he).resolve_left h0)⟩

theorem pencil_simple {u : ℂ} (hu : u ∈ regular) : (P - C u * Q).roots.Nodup := by
  apply simple_roots
  intro z hz hd
  have he := (pencil_iff (regular_iff.mp hu).1).mp hz
  obtain ⟨hD,hJ⟩ := regular_point (he.symm ▸ hu)
  apply hJ
  rw [(J_deriv hD).deriv, ← critical_eval]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_sub, eval_mul, eval_C, sub_eq_zero] at hd hz
  rw [hd,hz]
  ring

theorem regular_card {u : ℂ} (hu : u ∈ regular) : Nat.card (J ⁻¹' {u}) = 24 := by
  have he : J ⁻¹' {u} = {z | (P - C u * Q).eval z = 0} :=
    Set.ext fun _ => (pencil_iff (regular_iff.mp hu).1).symm
  have hp : P - C u * Q ≠ 0 := by
    intro h
    have := pencil_degree u
    simp [h] at this
  rw [he, card_zeroes hp (pencil_simple hu), pencil_degree]

theorem J_local : IsLocalHomeomorphOn J (J ⁻¹' regular) := by
  intro z hz
  obtain ⟨hd,hJ⟩ := regular_point hz
  have h : HasStrictDerivAt J (deriv J z) z := by
    rw [(J_deriv hd).deriv, ← critical_eval]
    exact (P.hasStrictDerivAt z).div (Q.hasStrictDerivAt z) (Q_ne hd)
  have h' := h.hasStrictFDerivAt_equiv hJ
  exact ⟨h'.toOpenPartialHomeomorph J, h'.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem regular_covering : IsCoveringMapOn J regular :=
  covering_of_card regular_open J_local (by decide : 0 < 24) fun _ => regular_card

end S3xS3.Decagon.Belyi
