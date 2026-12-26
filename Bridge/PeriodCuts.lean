module
public import EulerTube

/-! Two open arcs per periodic direction, including both components of their overlap. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.StandardTorusHomology
open Set Filter ContinuousMap
open scoped Topology ContinuousMap

namespace Stratum
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : Y → X} {n : ℕ}

/-- The fibres of a parametrization are the cosets of a positive rank lattice. -/
def Periodic (b : Y → X) : Prop :=
  ∃ (n : ℕ) (v : (Fin n → ℝ) →ₗ[ℝ] Y), 0 < n ∧ Function.Injective v ∧
    ∀ x y, b x = b y ↔ ∃ m : Fin n → ℤ, y - x = v (fun i ↦ (m i : ℝ))

structure Frame (b : Y → X) (n : ℕ) where
  v : (Fin n → ℝ) →ₗ[ℝ] Y
  l : Y →ₗ[ℝ] (Fin n → ℝ)
  left : ∀ a, l (v a) = a
  eq : ∀ x y, b x = b y ↔ ∃ m : Fin n → ℤ, y - x = v (fun i ↦ (m i : ℝ))

theorem Periodic.frame (h : Periodic b) : ∃ n, 0 < n ∧ Nonempty (Frame b n) := by
  obtain ⟨n,v,hn,hv,he⟩ := h
  obtain ⟨l,hl⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hv)
  exact ⟨n,hn,⟨⟨v,l,fun a ↦ LinearMap.congr_fun hl a,he⟩⟩⟩

namespace Frame
variable (F : Frame b n) {V : Set Y} {J : Finset (Fin n)} {i : Fin n}

def shift (i : Fin n) (x : Y) (t : ℝ) := x + F.v (Pi.single i t)

theorem shift_eq (i : Fin n) (x : Y) (m : ℤ) : b (F.shift i x m) = b x := by
  symm
  refine (F.eq _ _).mpr ⟨Pi.single i m,?_⟩
  simp only [shift,add_sub_cancel_left]
  congr 1
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

theorem coordinate (i : Fin n) (x : Y) (t : ℝ) : F.l (F.shift i x t) i = F.l x i + t := by
  simp [shift,F.left]

theorem integral (i : Fin n) {x y} (h : b x = b y) :
    ∃ m : ℤ, F.l y i - F.l x i = m := by
  obtain ⟨m,hm⟩ := (F.eq _ _).mp h
  refine ⟨m i,?_⟩
  rw [← Pi.sub_apply,← map_sub,hm,F.left]

/-- `J` records the remaining full directions of the cylinder. -/
structure Box (J : Finset (Fin n)) (V : Set Y) : Prop where
  nonempty : V.Nonempty
  isOpen : IsOpen V
  convex : Convex ℝ V
  narrow : ∀ i ∉ J, ∀ x ∈ V, ∀ y ∈ V, F.l y i - F.l x i < 1
  full : ∀ i ∈ J, ∀ x ∈ V, ∀ t, F.shift i x t ∈ V

theorem initial : F.Box Finset.univ univ :=
  ⟨univ_nonempty,isOpen_univ,convex_univ,by simp,by simp⟩

theorem Box.injective (h : F.Box ∅ V) : InjOn b V := by
  intro x hx y hy he
  obtain ⟨m,hm⟩ := (F.eq _ _).mp he
  have hzero : (fun i ↦ (m i : ℝ)) = 0 := by
    ext i
    have ha := h.narrow i (by simp) x hx y hy
    have hb := h.narrow i (by simp) y hy x hx
    have hl : F.l y i - F.l x i = m i := by rw [← Pi.sub_apply,← map_sub,hm,F.left]
    have hp : (-1 : ℤ) < m i := by exact_mod_cast (show (-1 : ℝ) < m i by linarith)
    have hq : m i < 1 := by exact_mod_cast (show (m i : ℝ) < 1 by linarith)
    simp [show m i = 0 by omega]
  rw [hzero,map_zero,sub_eq_zero] at hm
  exact hm.symm

def cut (V : Set Y) (i : Fin n) (a c : ℝ) := {x ∈ V | F.l x i ∈ Ioo a c}

theorem Box.cut [FiniteDimensional ℝ Y] (h : F.Box (insert i J) V) (hi : i ∉ J)
    (a c : ℝ) (ha : a < c) (hc : c - a ≤ 1) : F.Box J (F.cut V i a c) := by
  have he : F.cut V i a c = V ∩ ((LinearMap.proj i ∘ₗ F.l) ⁻¹' Ioo a c) := rfl
  refine ⟨?_,he ▸ ?_,he ▸ ?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.nonempty
    obtain ⟨z,ha',hc'⟩ := exists_between ha
    exact ⟨F.shift i x (z-F.l x i),h.full _ (Finset.mem_insert_self _ _) x hx _,
      by rw [F.coordinate,add_sub_cancel]; exact ⟨ha',hc'⟩⟩
  · exact h.isOpen.inter (isOpen_Ioo.preimage (LinearMap.proj i ∘ₗ F.l).continuous_of_finiteDimensional)
  · exact h.convex.inter ((convex_Ioo _ _).linear_preimage _)
  · rintro j hj x ⟨hx,hx',_⟩ y ⟨hy,_,hy'⟩
    by_cases e : j = i
    · subst j; linarith
    · exact h.narrow j (by simp [hj,e]) x hx y hy
  · rintro j hj x ⟨hx,hx'⟩ t
    refine ⟨h.full j (Finset.mem_insert_of_mem hj) x hx t,?_⟩
    have hne : i ≠ j := fun e ↦ hi (e ▸ hj)
    simpa [shift,F.left,Pi.single_eq_of_ne hne] using hx'


theorem Box.translate (h : F.Box (insert i J) V) {x : Y} (hx : x ∈ V) (m : ℤ)
    {a c : ℝ} (hz : F.l x i + m ∈ Ioo a c) : b x ∈ b '' F.cut V i a c :=
  ⟨_,⟨h.full _ (Finset.mem_insert_self i J) x hx _,by rw [F.coordinate]; exact hz⟩,
    F.shift_eq i x m⟩

theorem Box.cover (h : F.Box (insert i J) V) :
    b '' V = b '' F.cut V i (-1/8) (5/8) ∪ b '' F.cut V i (3/8) (9/8) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let m := -⌊F.l x i⌋
    have ha : 0 ≤ F.l x i + m := by
      dsimp [m]; rw [Int.cast_neg]; linarith [Int.floor_le (F.l x i)]
    have hc : F.l x i + m < 1 := by
      dsimp [m]; rw [Int.cast_neg]; linarith [Int.lt_floor_add_one (F.l x i)]
    by_cases e : F.l x i + m < 5/8
    · exact Or.inl (h.translate F hx m ⟨by linarith,e⟩)
    · exact Or.inr (h.translate F hx m ⟨by linarith,by linarith⟩)
  · exact union_subset (image_mono fun _ hx ↦ hx.1) (image_mono fun _ hx ↦ hx.1)

private theorem possible {x y : ℝ} (hx : x ∈ Ioo (-1/8) (5/8)) (hy : y ∈ Ioo (3/8) (9/8))
    (m : ℤ) (he : y - x = m) : x ∈ Ioo (-1/8) (1/8) ∨ x ∈ Ioo (3/8) (5/8) := by
  have h₁ : (-1 : ℤ) < m := by
    exact_mod_cast (show (-1 : ℝ) < m by linarith [hx.2,hy.1])
  have h₂ : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith [hx.1,hy.2])
  rcases (show m = 0 ∨ m = 1 by omega) with e|e <;> rw [e] at he <;> norm_num at he
  · exact Or.inr ⟨by linarith [hy.1],hx.2⟩
  · exact Or.inl ⟨hx.1,by linarith [hy.2]⟩

theorem Box.overlap (h : F.Box (insert i J) V) :
    b '' F.cut V i (-1/8) (5/8) ∩ b '' F.cut V i (3/8) (9/8) =
    b '' F.cut V i (-1/8) (1/8) ∪ b '' F.cut V i (3/8) (5/8) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,⟨hx,hx'⟩,rfl⟩,y,⟨_,hy'⟩,he⟩
    obtain ⟨m,hm⟩ := F.integral i he.symm
    exact (possible hx' hy' m hm).imp (fun hz ↦ ⟨x,⟨hx,hz⟩,rfl⟩)
      fun hz ↦ ⟨x,⟨hx,hz⟩,rfl⟩
  · rintro _ (⟨x,⟨hx,ha,hc⟩,rfl⟩|⟨x,⟨hx,ha,hc⟩,rfl⟩)
    · exact ⟨⟨x,⟨hx,ha,by linarith⟩,rfl⟩,h.translate F hx 1 (by
        rw [Int.cast_one]; exact ⟨by linarith,by linarith⟩)⟩
    · exact ⟨⟨x,⟨hx,by linarith,hc⟩,rfl⟩,⟨x,⟨hx,ha,by linarith⟩,rfl⟩⟩

theorem distinct (V : Set Y) (i : Fin n) :
    Disjoint (b '' F.cut V i (-1/8) (1/8)) (b '' F.cut V i (3/8) (5/8)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,⟨_,hx,hx'⟩,rfl⟩ ⟨y,⟨_,hy,hy'⟩,he⟩
  obtain ⟨m,hm⟩ := F.integral i he.symm
  have h₁ : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have h₂ : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

end Frame


variable [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [OpenBound X]
  [FiniteDimensional ℝ Y] {P : Set X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EvenNormal E]

omit [TopologicalSpace.MetrizableSpace X] in
/-- Every periodic direction gives two arcs with two disjoint overlap arcs. -/
private theorem glue_arcs {P A B C D : Set X} {c : ℤ}
    (hp : Euler P 0) (ha : IsOpen (P ∪ A) ∧ Euler (P ∪ A : Set X) c)
    (hb : IsOpen (P ∪ B) ∧ Euler (P ∪ B : Set X) c)
    (hc : IsOpen (P ∪ C) ∧ Euler (P ∪ C : Set X) c)
    (hd : IsOpen (P ∪ D) ∧ Euler (P ∪ D : Set X) c)
    (hi : A ∩ B = C ∪ D) (hj : Disjoint C D) :
    IsOpen (P ∪ (A ∪ B)) ∧ Euler (P ∪ (A ∪ B) : Set X) 0 := by
  have he : (P ∪ C) ∩ (P ∪ D) = P := by rw [← union_inter_distrib_left,
    disjoint_iff_inter_eq_empty.mp hj,union_empty]
  have hf : (P ∪ A) ∩ (P ∪ B) = (P ∪ C) ∪ (P ∪ D) := by
    rw [← union_inter_distrib_left,hi]
    grind
  rw [show P ∪ (A ∪ B) = (P ∪ A) ∪ (P ∪ B) by grind]
  refine ⟨ha.1.union hb.1,(Euler.union ha.1 hb.1 ha.2 hb.2 (c := c+c-0) ?_).congr
    (by ring)⟩
  rw [hf]
  exact Euler.union hc.1 hd.1 hc.2 hd.2 (by rw [he]; exact hp)

theorem Frame.euler (F : Frame b n) (ha : NormalChart.Along P b E) (hp : IsOpen P)
    (he : Euler P 0) (J : Finset (Fin n)) (V : Set Y) (h : F.Box J V) :
    IsOpen (P ∪ b '' V) ∧ Euler (P ∪ b '' V : Set X) (if J = ∅ then 1 else 0) := by
  induction J using Finset.induction_on generalizing V with
  | empty =>
    let _ := h.convex.contractibleSpace h.nonempty
    rw [ite_eq_left rfl,← range_domRestrict]
    exact (ha.restrict h.isOpen.isOpenEmbedding_subtypeVal).add (fun _ _ hxy ↦
      Subtype.ext (h.injective F (Subtype.property _) (Subtype.property _) hxy)) hp he
  | @insert i J hi ih =>
    rw [ite_eq_right (Finset.insert_ne_empty i J),h.cover F]
    exact glue_arcs he
      (ih _ (h.cut F hi (-1/8) (5/8) (by norm_num) (by norm_num)))
      (ih _ (h.cut F hi (3/8) (9/8) (by norm_num) (by norm_num)))
      (ih _ (h.cut F hi (-1/8) (1/8) (by norm_num) (by norm_num)))
      (ih _ (h.cut F hi (3/8) (5/8) (by norm_num) (by norm_num)))
      (h.overlap F) (F.distinct _ _)

theorem Periodic.add (h : Periodic b) (ha : NormalChart.Along P b E) (hp : IsOpen P)
    (he : Euler P 0) : IsOpen (P ∪ range b) ∧ Euler (P ∪ range b : Set X) 0 := by
  obtain ⟨n,hn,⟨F⟩⟩ := h.frame
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hv := F.euler ha hp he _ _ F.initial
  rw [image_univ,ite_eq_right hne] at hv
  exact hv


/-- The same computation after previously adjoining disjoint strata. -/
def Preserves (P T : Set X) : Prop := ∀ Q : Set X, P ⊆ Q → Disjoint Q T →
  IsOpen Q → Euler Q 0 → IsOpen (Q ∪ T) ∧ Euler (Q ∪ T : Set X) 0

theorem Periodic.preserves (h : Periodic b) (ha : NormalChart.Along P b E) :
    Preserves P (range b) := by
  intro Q hsub hd ho he
  exact h.add (ha.enlarge hsub fun y hy ↦ disjoint_left.mp hd hy ⟨y,rfl⟩) ho he

omit [TopologicalSpace.MetrizableSpace X] [OpenBound X] in
theorem finite {ι : Type} [Fintype ι] {T : ι → Set X} (hp : IsOpen P) (he : Euler P 0)
    (hd : ∀ i, Disjoint P (T i)) (hj : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    (h : ∀ i, Preserves P (T i)) :
    IsOpen (P ∪ ⋃ i, T i) ∧ Euler (P ∪ ⋃ i, T i : Set X) 0 := by
  classical
  suffices ∀ s : Finset ι, IsOpen (P ∪ ⋃ i ∈ s, T i) ∧ Euler (P ∪ ⋃ i ∈ s, T i : Set X) 0 by
    have ht : (⋃ i ∈ (Finset.univ : Finset ι), T i) = ⋃ i, T i := by simp
    rw [← ht]
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), T i) = ∅ by simp,union_empty]
    exact ⟨hp,he⟩
  | @insert i s hi ih =>
    have ht : P ∪ ⋃ j ∈ insert i s, T j = (P ∪ ⋃ j ∈ s, T j) ∪ T i := by
      rw [Finset.set_biUnion_insert]
      grind
    rw [ht]
    refine h i _ subset_union_left (disjoint_union_left.mpr ⟨hd i,?_⟩) ih.1 ih.2
    exact disjoint_iUnion_left.mpr fun j ↦ disjoint_iUnion_left.mpr fun hj' ↦
      hj (fun e ↦ hi (e ▸ hj'))


omit [TopologicalSpace.MetrizableSpace X] [OpenBound X] in
theorem Preserves.join {A B : Set X} (ha : Preserves P A) (hb : Preserves (P ∪ A) B)
    (hd : Disjoint A B) : Preserves P (A ∪ B) := by
  intro Q hq hj ho he
  obtain ⟨ha',hb'⟩ := disjoint_union_right.mp hj
  obtain ⟨ho',he'⟩ := ha Q hq ha' ho he
  rw [← union_assoc]
  exact hb _ (union_subset_union_left _ hq) (disjoint_union_left.mpr ⟨hb',hd⟩) ho' he'

omit [TopologicalSpace.MetrizableSpace X] [OpenBound X] in
theorem Preserves.both {A B : Set X} (ha : Preserves P A) (hb : Preserves P B)
    (hd : Disjoint A B) : Preserves P (A ∪ B) :=
  ha.join (fun Q hq ↦ hb Q (subset_union_left.trans hq)) hd

end Stratum

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Stratum.Frame.Box.cover
#print axioms S3xS3.Analysis.Stratum.Frame.Box.overlap
#print axioms S3xS3.Analysis.Stratum.Periodic.add
#print axioms S3xS3.Analysis.Stratum.Preserves.join
#print axioms S3xS3.Analysis.Stratum.finite
