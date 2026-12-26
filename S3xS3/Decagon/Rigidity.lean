module
public import S3xS3.Decagon.Dessin
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Rigidity of the 24 darts

The two operators must be identified simultaneously. It suffices to know
transitivity, the fixed-point-free orders three and two, and *at least*
five fixed darts of their product. The long orbit is a consequence.
-/

@[expose] public section
namespace S3xS3.Decagon.Dessin
open Set

structure Pattern (α : Type*) where
  r : α → α
  m : α → α
  rotation : ∀ x, r (r (r x)) = x ∧ r x ≠ x
  pair : ∀ x, m (m x) = x ∧ m x ≠ x
  card : Nat.card α = 24
  f : Fin 5 → α
  inj : Function.Injective f
  cusp : ∀ i, r (m (f i)) = f i
  reaches : ∀ U : Set α, MapsTo r U U → MapsTo m U U → U.Nonempty → ∀ x, x ∈ U

namespace Pattern
variable {α : Type*} (P : Pattern α)

include P in
theorem finite : Finite α := Nat.finite_of_card_ne_zero (by rw [P.card]; decide)

@[simp] theorem rrr (x) : P.r (P.r (P.r x)) = x := (P.rotation x).1
@[simp] theorem mm (x) : P.m (P.m x) = x := (P.pair x).1
theorem r_ne (x) : P.r x ≠ x := (P.rotation x).2
theorem m_ne (x) : P.m x ≠ x := (P.pair x).2
theorem r_inj : Function.Injective P.r := fun x y h =>
  (P.rrr x).symm.trans ((congrArg (P.r ∘ P.r) h).trans (P.rrr y))
theorem m_inj : Function.Injective P.m := fun x y h =>
  (P.mm x).symm.trans ((congrArg P.m h).trans (P.mm y))

/-- The three darts at a vertex. -/
def V (x : α) : Set α := {x, P.r x, P.r (P.r x)}

theorem mem_V {x y} : y ∈ P.V x ↔ y = x ∨ y = P.r x ∨ y = P.r (P.r x) := Iff.rfl

theorem self_V (x) : x ∈ P.V x := .inl rfl

theorem V_r (x) : P.V (P.r x) = P.V x := by
  ext y
  simp only [P.mem_V,rrr]
  tauto

theorem V_eq {x y} (h : y ∈ P.V x) : P.V y = P.V x := by
  rcases P.mem_V.mp h with rfl | rfl | rfl <;> simp only [V_r]

theorem r_V {x y} (h : y ∈ P.V x) : P.r y ∈ P.V x := by
  rw [← P.V_eq h,← P.V_r y]
  exact P.self_V _

theorem V_card (x) : (P.V x).ncard = 3 := by
  have h : x ∉ ({P.r x,P.r (P.r x)} : Set α) := by
    rintro (h|h)
    · exact P.r_ne x h.symm
    · exact P.r_ne x ((congrArg P.r (show x = P.r (P.r x) from h)).trans (P.rrr x))
  rw [V,ncard_insert_of_notMem h,ncard_pair (P.r_ne _).symm]

theorem V_small (x y) : (P.V x ∪ P.V y).ncard ≤ 6 := by
  apply (ncard_union_le _ _).trans
  rw [V_card,V_card]

/-- The stem at a leaf is the only dart at that vertex not in a loop. -/
def stems : Set α := range (P.r ∘ P.f)
def leaves : Set α := P.stems ∪ (P.r '' P.stems) ∪ (P.r '' (P.r '' P.stems))
def inner : Set α := P.leavesᶜ
def edges : Set α := {x | x ∈ P.inner ∧ P.m x ∈ P.inner}

theorem loop {x} (hx : x ∈ P.stems) : P.m (P.r x) = P.r (P.r x) := by
  obtain ⟨i,rfl⟩ := hx
  have h : P.m (P.f i) = P.r (P.r (P.f i)) := P.r_inj (by rw [P.cusp,P.rrr])
  simp only [Function.comp_apply,← h,mm,P.cusp]

theorem loop' {x} (hx : x ∈ P.stems) : P.m (P.r (P.r x)) = P.r x := by
  rw [← P.loop hx,mm]

theorem r_not_stem {x} (hx : x ∈ P.stems) : P.r x ∉ P.stems := by
  intro h
  have e := P.loop h
  rw [P.loop' hx,P.rrr] at e
  exact P.r_ne x e

theorem mem_leaves {x} : x ∈ P.leaves ↔ ∃ p ∈ P.stems, x ∈ P.V p := by
  constructor
  · rintro ((h|⟨p,hp,rfl⟩)|⟨_,⟨p,hp,rfl⟩,rfl⟩)
    · exact ⟨x,h,P.self_V x⟩
    · exact ⟨p,hp,.inr (.inl rfl)⟩
    · exact ⟨p,hp,.inr (.inr rfl)⟩
  · rintro ⟨p,hp,h⟩
    rcases P.mem_V.mp h with rfl|rfl|rfl
    · exact .inl (.inl hp)
    · exact .inl (.inr ⟨p,hp,rfl⟩)
    · exact .inr ⟨_,⟨p,hp,rfl⟩,rfl⟩

theorem inner_r {x} (h : x ∈ P.inner) : P.r x ∈ P.inner := by
  intro hr
  obtain ⟨p,hp,hv⟩ := P.mem_leaves.mp hr
  apply h
  exact P.mem_leaves.mpr ⟨p,hp,by rw [← P.V_eq hv,V_r]; exact P.self_V x⟩

theorem card_stems : P.stems.ncard = 5 := by
  rw [stems,ncard_range_of_injective (P.r_inj.comp P.inj),Nat.card_fin]

theorem card_inner : P.inner.ncard = 9 := by
  have := P.finite
  have hd : Disjoint P.stems (P.r '' P.stems) := by
    rw [disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    exact P.r_not_stem hx h
  have hd' : Disjoint (P.stems ∪ (P.r '' P.stems)) (P.r '' (P.r '' P.stems)) := by
    rw [disjoint_left]
    rintro _ h ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rcases h with h|⟨y,hy,he⟩
    · exact P.r_not_stem h (by rw [P.rrr]; exact hx)
    · exact P.r_not_stem hx ((P.r_inj he) ▸ hy)
  rw [inner,leaves,ncard_compl,P.card,ncard_union_eq hd',ncard_union_eq hd,
    ncard_image_of_injective _ P.r_inj,ncard_image_of_injective _ P.r_inj,
    ncard_image_of_injective _ P.r_inj,P.card_stems]

theorem stem_mate {x} (hx : x ∈ P.stems) : P.m x ∈ P.inner := by
  intro h
  obtain ⟨y,hy,hv⟩ := P.mem_leaves.mp h
  have hs : ∀ {a b}, a ∈ P.stems → b ∈ P.stems → P.m a ∈ P.V b → P.m a = b := by
    intro a b ha hb hm
    rcases P.mem_V.mp hm with e|e|e
    · exact e
    · have h' := congrArg P.m e
      rw [P.mm,P.loop hb] at h'
      rw [h'] at ha
      exact (P.r_not_stem ha (by rw [P.rrr]; exact hb)).elim
    · have h' := congrArg P.m e
      rw [P.mm,P.loop' hb] at h'
      rw [h'] at ha
      exact (P.r_not_stem hb ha).elim
  have he := hs hx hy hv
  have stable {a b t} (ha : a ∈ P.stems) (hab : P.m a = b) (ht : t ∈ P.V a) :
      P.m t ∈ P.V a ∪ P.V b := by
    rcases P.mem_V.mp ht with rfl|rfl|rfl
    · exact .inr (hab.symm ▸ P.self_V _)
    · rw [P.loop ha]
      exact .inl (.inr (.inr rfl))
    · rw [P.loop' ha]
      exact .inl (.inr (.inl rfl))
  have hall : (univ : Set α) ⊆ P.V x ∪ P.V y := by
    have hxy : P.m y = x := by rw [← he,P.mm]
    intro z _
    refine P.reaches _ ?_ ?_ ⟨x,.inl (P.self_V x)⟩ z
    · intro t ht
      exact ht.imp (fun h => P.r_V h) (fun h => P.r_V h)
    · rintro t (ht|ht)
      · exact stable hx he ht
      · exact (stable hy hxy ht).symm
  have := P.finite
  have H := (ncard_le_ncard hall).trans (P.V_small x y)
  rw [ncard_univ,P.card] at H
  omega

theorem mate_leaf {x} (hx : x ∈ P.inner) (hm : P.m x ∈ P.leaves) : P.m x ∈ P.stems := by
  obtain ⟨p,hp,hv⟩ := P.mem_leaves.mp hm
  rcases P.mem_V.mp hv with e|e|e
  · exact e.symm ▸ hp
  · have h := congrArg P.m e
    rw [P.mm,P.loop hp] at h
    exact (hx (P.mem_leaves.mpr ⟨p,hp,.inr (.inr h)⟩)).elim
  · have h := congrArg P.m e
    rw [P.mm,P.loop' hp] at h
    exact (hx (P.mem_leaves.mpr ⟨p,hp,.inr (.inl h)⟩)).elim

theorem m_edges {x} (hx : x ∈ P.edges) : P.m x ∈ P.edges :=
  ⟨hx.2,by rw [mm]; exact hx.1⟩

theorem card_edges : P.edges.ncard = 4 := by
  have := P.finite
  have hsub : P.m '' P.stems ⊆ P.inner := by
    rintro _ ⟨x,hx,rfl⟩
    exact P.stem_mate hx
  have he : P.edges = P.inner \ (P.m '' P.stems) := by
    ext x
    constructor
    · rintro ⟨hx,hm⟩
      refine ⟨hx,?_⟩
      rintro ⟨t,ht,rfl⟩
      rw [P.mm] at hm
      exact hm (.inl (.inl ht))
    · rintro ⟨hx,hm⟩
      exact ⟨hx,fun h => hm ⟨_,P.mate_leaf hx h,P.mm x⟩⟩
  rw [he,ncard_sdiff hsub,P.card_inner,ncard_image_of_injective _ P.m_inj,P.card_stems]


/-- A set of inner vertices invariant under crossing inner edges is all
or nothing. To see this, add the leaves incident to those vertices. -/
theorem inner_reaches {U : Set α} (hr : MapsTo P.r U U)
    (hm : ∀ x ∈ P.edges, x ∈ U → P.m x ∈ U) {x} (hx : x ∈ P.inner) (hu : x ∈ U) :
    P.inner ⊆ U := by
  let W := {t | (t ∈ P.inner ∧ t ∈ U) ∨ ∃ s ∈ P.stems, t ∈ P.V s ∧ P.m s ∈ U}
  have hR : MapsTo P.r W W := by
    rintro t (⟨ht,h⟩|⟨s,hs,hv,h⟩)
    · exact .inl ⟨P.inner_r ht,hr h⟩
    · exact .inr ⟨s,hs,P.r_V hv,h⟩
  have hM : MapsTo P.m W W := by
    rintro t (⟨ht,h⟩|⟨s,hs,hv,h⟩)
    · by_cases hmt : P.m t ∈ P.leaves
      · exact .inr ⟨P.m t,P.mate_leaf ht hmt,P.self_V _,by rwa [mm]⟩
      · exact .inl ⟨hmt,hm t ⟨ht,hmt⟩ h⟩
    · rcases P.mem_V.mp hv with rfl|rfl|rfl
      · exact .inl ⟨P.stem_mate hs,h⟩
      · rw [P.loop hs]
        exact .inr ⟨_,hs,.inr (.inr rfl),h⟩
      · rw [P.loop' hs]
        exact .inr ⟨_,hs,.inr (.inl rfl),h⟩
  intro y hy
  rcases P.reaches W hR hM ⟨x,.inl ⟨hx,hu⟩⟩ y with h|⟨s,hs,hv,_⟩
  · exact h.2
  exact (hy (P.mem_leaves.mpr ⟨s,hs,hv⟩)).elim

theorem not_two (x y : α) : ¬ P.inner ⊆ P.V x ∪ P.V y := by
  intro h
  have := P.finite
  have H := (ncard_le_ncard h).trans (P.V_small x y)
  rw [P.card_inner] at H
  omega

theorem edges_nonempty : P.edges.Nonempty := by
  have := P.finite
  exact (ncard_pos (Set.toFinite _)).mp (by rw [P.card_edges]; decide)

theorem center : ∃ a ∈ P.edges, P.r a ∈ P.edges ∧ P.m a ≠ P.r a := by
  by_contra! h
  obtain ⟨a,ha⟩ := P.edges_nonempty
  have hsame {x t} (hx : x ∈ P.edges) (ht : t ∈ P.edges) (hv : t ∈ P.V x) :
      P.m t = P.m x ∨ P.m t = x := by
    rcases P.mem_V.mp hv with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (by rw [← h x hx ht,mm])
    · exact .inr ((h _ ht (by rw [rrr]; exact hx)).trans (P.rrr x))
  apply P.not_two a (P.m a)
  apply P.inner_reaches _ _ ha.1 (.inl (P.self_V _))
  · intro t ht
    exact ht.imp (fun h => P.r_V h) (fun h => P.r_V h)
  · rintro t ht (hv|hv)
    · rcases hsame ha ht hv with e|e
      · rw [e]; exact .inr (P.self_V _)
      · rw [e]; exact .inl (P.self_V _)
    · rcases hsame (P.m_edges ha) ht hv with e|e
      · rw [e,mm]; exact .inl (P.self_V _)
      · rw [e]; exact .inr (P.self_V _)

theorem no_two_edges (x y) : ¬ P.edges ⊆ P.V x ∪ P.V y := by
  intro h
  obtain ⟨a,ha⟩ := P.edges_nonempty
  apply P.not_two x y
  refine P.inner_reaches ?_ (fun _ ht _ => h (P.m_edges ht)) ha.1 (h ha)
  intro t ht
  exact ht.imp (fun h => P.r_V h) (fun h => P.r_V h)

theorem four_edges {a} (ha : a ∈ P.edges) (hr : P.r a ∈ P.edges)
    (hne : P.m a ≠ P.r a) :
    P.edges = {a,P.r a,P.m a,P.m (P.r a)} := by
  have := P.finite
  have h₁ : P.m a ≠ P.m (P.r a) := fun h => P.r_ne a (P.m_inj h).symm
  have h₂ : P.m (P.r a) ≠ a := fun h => hne ((congrArg P.m h).symm.trans (P.mm _))
  have h₃ : P.r a ∉ ({P.m a,P.m (P.r a)} : Set α) := by
    simp [hne.symm,(P.m_ne _).symm]
  have h₄ : a ∉ ({P.r a,P.m a,P.m (P.r a)} : Set α) := by
    simp [(P.r_ne _).symm,(P.m_ne _).symm,h₂.symm]
  symm
  refine eq_of_subset_of_ncard_le ?_ ?_
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [ha,hr,P.m_edges ha,P.m_edges hr]
  · rw [ncard_insert_of_notMem h₄,ncard_insert_of_notMem h₃,ncard_pair h₁,P.card_edges]

theorem three_nodes {a} (he : P.edges = {a,P.r a,P.m a,P.m (P.r a)}) :
    P.V a ≠ P.V (P.m a) ∧ P.V a ≠ P.V (P.m (P.r a)) ∧
      P.V (P.m a) ≠ P.V (P.m (P.r a)) := by
  have hs : P.edges ⊆ P.V a ∪ P.V (P.m a) ∪ P.V (P.m (P.r a)) := by
    rw [he]
    intro t ht
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact .inl (.inl (P.self_V _))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inr (P.self_V _))
    · exact .inr (P.self_V _)
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [← h,union_self] at hs
    exact P.no_two_edges _ _ hs
  · rw [← h,union_comm _ (P.V a),← union_assoc,union_self] at hs
    exact P.no_two_edges _ _ hs
  · rw [← h,union_assoc,union_self] at hs
    exact P.no_two_edges _ _ hs


/-- Starting at the middle vertex, the other five incidences are stems. -/
theorem shape : ∃ a b c,
    P.m a = b ∧ P.m (P.r a) = c ∧
    P.m (P.r (P.r a)) ∈ P.stems ∧
    P.m (P.r b) ∈ P.stems ∧ P.m (P.r (P.r b)) ∈ P.stems ∧
    P.m (P.r c) ∈ P.stems ∧ P.m (P.r (P.r c)) ∈ P.stems := by
  obtain ⟨a,ha,hr,hne⟩ := P.center
  have he := P.four_edges ha hr hne
  obtain ⟨hab,hac,hbc⟩ := P.three_nodes he
  let b := P.m a
  let c := P.m (P.r a)
  have hb : b ∈ P.inner := ha.2
  have hc : c ∈ P.inner := hr.2
  have edge {x} (hx : x ∈ P.edges) : x = a ∨ x = P.r a ∨ x = b ∨ x = c := by
    rw [he] at hx
    exact hx
  have stem {x} (hx : x ∈ P.inner) (hn : x ∉ P.edges) : P.m x ∈ P.stems := by
    apply P.mate_leaf hx
    by_contra hm
    exact hn ⟨hx,hm⟩
  have other {x} (hx : x ∈ P.inner) (hxa : P.V x ≠ P.V a)
      (hxb : P.V x ≠ P.V b) (hxc : x ≠ c) : P.m x ∈ P.stems := by
    apply stem hx
    intro h
    rcases edge h with rfl|rfl|e|e
    · exact hxa rfl
    · exact hxa (P.V_r a)
    · exact hxb (congrArg P.V e)
    · exact hxc e
  have r2 (x) : P.r (P.r x) ≠ x := fun e => P.r_ne x ((congrArg P.r e).symm.trans (P.rrr x))
  refine ⟨a,b,c,rfl,rfl,?_,?_,?_,?_,?_⟩
  · apply stem (P.inner_r hr.1)
    intro h
    rcases edge h with h|h|h|h
    · exact r2 a h
    · exact P.r_ne _ h
    · exact hab (by rw [← P.V_r a,← P.V_r (P.r a),h])
    · exact hac (by rw [← P.V_r a,← P.V_r (P.r a),h])
  · apply stem (P.inner_r hb)
    intro h
    rcases edge h with h|h|h|h
    · exact hab ((congrArg P.V h).symm.trans (P.V_r b))
    · exact hab (congrArg P.V (P.r_inj h).symm)
    · exact P.r_ne _ h
    · exact hbc ((P.V_r b).symm.trans (congrArg P.V h))
  · apply stem (P.inner_r (P.inner_r hb))
    intro h
    rcases edge h with h|h|h|h
    · exact hab (((congrArg P.V h).symm.trans (P.V_r _)).trans (P.V_r _))
    · exact hab (((P.V_r a).symm.trans (congrArg P.V h).symm).trans
        ((P.V_r _).trans (P.V_r _)))
    · exact r2 b h
    · exact hbc (((P.V_r b).symm.trans (P.V_r _).symm).trans (congrArg P.V h))
  · exact other (P.inner_r hc) (by rw [V_r]; exact hac.symm)
      (by rw [V_r]; exact hbc.symm) (P.r_ne _)
  · exact other (P.inner_r (P.inner_r hc)) (by rw [V_r,V_r]; exact hac.symm)
      (by rw [V_r,V_r]; exact hbc.symm) (r2 _)

open Matrix in
set_option maxHeartbeats 1000000 in
theorem label : ∃ e : Dart → α,
    (∀ i, e (rot i) = P.r (e i)) ∧ (∀ i, e (mate i) = P.m (e i)) := by
  obtain ⟨a,b,c,hb,hc,hv,hw,ht,hp,hu⟩ := P.shape
  let p := P.m (P.r c)
  let u := P.m (P.r (P.r c))
  let v := P.m (P.r (P.r a))
  let w := P.m (P.r b)
  let t := P.m (P.r (P.r b))
  refine ⟨![P.r p,P.r (P.r p),p, P.r c,P.r (P.r c),c, P.r a,P.r (P.r a),a,
    b,P.r b,P.r (P.r b), t,P.r t,P.r (P.r t), P.r u,P.r (P.r u),u,
    P.r v,P.r (P.r v),v, P.r w,P.r (P.r w),w],?_,?_⟩
  · intro i
    fin_cases i <;> first | rfl | exact (P.rrr _).symm
  · have hb' : P.m b = a := by rw [← hb,mm]
    have hc' : P.m c = P.r a := by rw [← hc,mm]
    intro i
    fin_cases i <;> first
      | rfl
      | exact (P.mm _).symm
      | exact hb.symm
      | exact hb'.symm
      | exact hc.symm
      | exact hc'.symm
      | exact (P.loop hp).symm
      | exact (P.loop' hp).symm
      | exact (P.loop hu).symm
      | exact (P.loop' hu).symm
      | exact (P.loop hv).symm
      | exact (P.loop' hv).symm
      | exact (P.loop hw).symm
      | exact (P.loop' hw).symm
      | exact (P.loop ht).symm
      | exact (P.loop' ht).symm

/-- One bijection intertwines both operators. Surjectivity follows from
connectedness of the given action, then equality of cardinalities suffices. -/
theorem simultaneous : ∃ e : Dart ≃ α,
    (∀ i, e (rot i) = P.r (e i)) ∧ (∀ i, e (mate i) = P.m (e i)) := by
  obtain ⟨e,hr,hm⟩ := P.label
  have hs : Function.Surjective e := by
    apply P.reaches (range e) _ _ (range_nonempty e)
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,hr i⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,hm i⟩
  have hi := hs.bijective_of_nat_card_le (by rw [P.card,Nat.card_fin])
  exact ⟨Equiv.ofBijective e hi,hr,hm⟩

end Pattern
end S3xS3.Decagon.Dessin
