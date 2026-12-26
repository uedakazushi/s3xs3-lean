module
public import LocalEdges

/-! Gluing edge primitives across the missing points by vertex corrections. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.Hurewicz.Chains
open SphereSixComplex.StandardCircleHomologyLiftDegree
open scoped Topology ContinuousMap

namespace Cochains

local notation "I" => unitInterval
variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup G]
open Set Filter
variable {ω : Two X G} {P : Set X} {B : One X G}

/-- The correction at a missing vertex is determined by any sufficiently short
edge from it to the regular locus. -/
def Correction (P : Set X) (b c : One X G) (x : X) (k : G) : Prop :=
  ∃ V ∈ 𝓝 x, ∀ p : C(I,X), p 0 = x → p 1 ∈ P → (∀ t, p t ∈ V) → c p - b p = k

theorem Piece.correction (hP : Adapted P) {V W : Set X} {x : X} {b c : One X G}
    (hb : Piece P ω B V b) (hc : Piece P ω B W c) (hv : V ∈ 𝓝 x) (hw : W ∈ 𝓝 x) :
    ∃ k, Correction P b c x k := by
  obtain ⟨D,ho,hx,hd,hs,hc'⟩ := hP x _ (inter_mem hv hw)
  obtain ⟨a,ha,he⟩ := hb.difference hc hd hs hc'
  refine ⟨a x,D,ho.mem_nhds hx,fun p hp hp' h ↦ ?_⟩
  rw [← neg_sub, he p h, grad, hp,ha _ ⟨h 1,hp'⟩, zero_sub, neg_neg]

theorem Correction.compare (hP : Adapted P) {b c d : One X G} {x : X} {k l : G}
    (hk : Correction P b d x k) (hl : Correction P c d x l)
    {D : Set X} (hx : D ∈ 𝓝 x) {a : X → G} (ha : ∀ y ∈ D ∩ P, a y = 0)
    (he : ∀ p : C(I,X), (∀ t, p t ∈ D) → b p - c p = grad a p) :
    k - l = a x := by
  obtain ⟨V,hV,hv⟩ := hk
  obtain ⟨W,hW,hw⟩ := hl
  obtain ⟨p,hp,hp',h⟩ := hP.escape (inter_mem hx (inter_mem hV hW))
  have hf := he p (fun t ↦ (h t).1)
  rw [grad,hp,ha _ ⟨(h 1).1,hp'⟩,zero_sub] at hf
  rw [← hv p hp hp' (fun t ↦ (h t).2.1),← hw p hp hp' (fun t ↦ (h t).2.2),
    sub_sub_sub_cancel_left, ← neg_sub, hf, neg_neg]

theorem overlap {V W : Set X} (hv : IsOpen V) (hw : IsOpen W) {b c : One X G}
    (hb : Piece P ω B V b) (hc : Piece P ω B W c) (hP : Adapted P)
    {d : X → One X G} {r s : X → G}
    (hr : ∀ x ∈ V, Correction P b (d x) x (r x))
    (hs : ∀ x ∈ W, Correction P c (d x) x (s x))
    (p : C(I,X)) (hp : ∀ t, p t ∈ V ∩ W) :
    (b - grad r) p = (c - grad s) p := by
  refine closed_zero (ω := ω) (V := V ∩ W) ?_ ?_ ?_ p hp
  · intro σ hσ
    rw [δ_sub, grad_closed,sub_zero,hb.equation _ (fun t ↦ (hσ t).1)]
  · intro σ hσ
    rw [δ_sub, grad_closed,sub_zero,hc.equation _ (fun t ↦ (hσ t).2)]
  intro x hx
  obtain ⟨D,ho,hx',hd,h₁,h₂⟩ := hP x _ ((hv.inter hw).mem_nhds hx)
  obtain ⟨a,ha,he⟩ := hb.difference hc hd h₁ h₂
  have eq (y) (hy : y ∈ D) : r y - s y = a y :=
    (hr y (hd hy).1).compare hP (hs y (hd hy).2) (ho.mem_nhds hy) ha he
  refine ⟨D,ho.mem_nhds hx',fun q hq ↦ ?_⟩
  have h := he q hq
  rw [grad,← eq _ (hq 1),← eq _ (hq 0)] at h
  simp only [Pi.sub_apply,grad,sub_eq_iff_eq_add.mp h]
  abel

theorem glue_edges (hP : Adapted P) (h : ∀ x, Near P ω B x) :
    LocallyPrimitive ω := by
  classical
  choose V b ho hv hb using h
  have ex (i x : X) : ∃ k, x ∈ V i → Correction P (b i) (b x) x k := by
    by_cases hx : x ∈ V i
    · obtain ⟨k,hk⟩ := (hb i).correction hP (hb x) ((ho i).mem_nhds hx)
        ((ho x).mem_nhds (hv x))
      exact ⟨k,fun _ ↦ hk⟩
    exact ⟨0,fun hx' ↦ (hx hx').elim⟩
  choose r hr using ex
  let c := fun i ↦ b i - grad (r i)
  let a : One X G := fun p ↦ if e : ∃ i, ∀ t, p t ∈ V i then c e.choose p else 0
  have ha (i) (p : C(I,X)) (hp : ∀ t, p t ∈ V i) : a p = c i p := by
    have he : ∃ j, ∀ t, p t ∈ V j := ⟨i,hp⟩
    unfold a
    rw [dite_eq_left he]
    exact overlap (ho _) (ho _) (hb _) (hb _) hP (hr _) (hr _) p
      (fun t ↦ ⟨he.choose_spec t,hp t⟩)
  refine ⟨a,fun x ↦ ⟨V x,ho x,hv x,?_⟩⟩
  intro σ hσ
  have h' (i) : a (edge σ i) = c x (edge σ i) :=
    ha x _ (fun t ↦ hσ (simplexFace 1 i (Convexity.StdSimplex.homeomorphI.symm t)))
  have he : δ a σ = δ (c x) σ := by rw [δ,h',h',h']; rfl
  rw [he,show c x = b x - grad (r x) from rfl,δ_sub,grad_closed,sub_zero,
    (hb x).equation _ hσ]

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.overlap
#print axioms S3xS3.Analysis.Cochains.glue_edges
