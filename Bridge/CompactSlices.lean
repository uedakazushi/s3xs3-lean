module
public import RegularGerm

/-! A smooth family through the identity on a compact manifold consists locally of diffeomorphisms. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open Wikipedia.SmoothSixDPoincare NoExoticSixSphere
namespace Germ
variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

theorem near_slice {X : Type} [TopologicalSpace X] [CompactSpace X]
    {s : ℝ} {U : Set (ℝ × X)} (ho : IsOpen U) (h : ∀ x, (s,x) ∈ U) :
    ∀ᶠ t in 𝓝 s, ∀ x, (t,x) ∈ U := by
  have hK : ({s} : Set ℝ) ×ˢ (univ : Set X) ⊆ U := by
    rintro ⟨_,x⟩ ⟨rfl : _ = s,_⟩
    exact h x
  obtain ⟨u,v,hu,_,hs,hv,huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hK
  filter_upwards [hu.mem_nhds (hs rfl)] with t ht
  exact fun x ↦ huv ⟨ht,hv (mem_univ x)⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]

theorem slices [Nonempty X] {f : ℝ × X → X} {s : ℝ}
    (hf : ∀ x, ∀ᶠ z in 𝓝 (s,x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) I ∞ f z)
    (hfix : ∀ x, f (s,x) = x) :
    ∀ᶠ t in 𝓝 s, ∃ D : X ≃ₘ⟮I,I⟯ X, ∀ x, D x = f (t,x) := by
  let K := ({s} : Set ℝ) ×ˢ (univ : Set X)
  let L (z : ℝ × X) := (z.1,f z)
  have he (z) (hz : z ∈ K) : L z = z := by
    obtain ⟨t,x⟩ := z
    have ht : t = s := hz.1
    subst t
    exact Prod.ext rfl (hfix x)
  have hi : InjOn L K := fun x hx y hy heq ↦ (he x hx).symm.trans (heq.trans (he y hy))
  have hl : ∀ z ∈ K, IsLocalDiffeomorphAt ((𝓘(ℝ,ℝ)).prod I) ((𝓘(ℝ,ℝ)).prod I) ∞ L z := by
    rintro ⟨t,x⟩ h
    have ht : t = s := h.1
    subst t
    exact lift_local (hf x) hfix
  obtain ⟨Φ,hΦ,_,heq⟩ := exists_partialDiffeomorph_near_compact
    (isCompact_singleton.prod isCompact_univ) hi hl isOpen_univ (subset_univ _)
  have h₁ (x : X) : (s,x) ∈ Φ.source := hΦ ⟨rfl,mem_univ _⟩
  have h₂ (x : X) : (s,x) ∈ Φ.target := by
    have hx := Φ.map_source (h₁ x)
    change (Φ : ℝ × X → ℝ × X) (s,x) ∈ Φ.target at hx
    rw [heq,he (s,x) ⟨rfl,mem_univ _⟩] at hx
    exact hx
  filter_upwards [near_slice Φ.open_source h₁,near_slice Φ.open_target h₂] with t ht ht'
  let g (x : X) := (Φ.symm (t,x)).2
  have hι : ContMDiff I ((𝓘(ℝ,ℝ)).prod I) ∞ (fun x : X ↦ (t,x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hleft (x : X) : g (f (t,x)) = x := by
    change (Φ.symm (L (t,x))).2 = x
    rw [← heq]
    exact congrArg Prod.snd (Φ.left_inv (ht x))
  have hright (x : X) : f (t,g x) = x := by
    have h : L (Φ.symm (t,x)) = (t,x) := by
      rw [← heq]
      exact Φ.right_inv (ht' x)
    have hh : (Φ.symm (t,x)).1 = t := congrArg Prod.fst h
    change f (t,(Φ.symm (t,x)).2) = x
    exact (congrArg f (Prod.ext hh.symm rfl : (t,(Φ.symm (t,x)).2) = Φ.symm (t,x))).trans
      (congrArg Prod.snd h)
  have hd : ContMDiff I I ∞ (fun x ↦ f (t,x)) := by
    change ContMDiff I I ∞ (fun x ↦ (L (t,x)).2)
    rw [← heq]
    exact (Φ.contMDiffOn.comp_contMDiff hι ht).snd
  have hg : ContMDiff I I ∞ g := (Φ.contMDiffOn_invFun.comp_contMDiff hι ht').snd
  exact ⟨⟨⟨_,g,hleft,hright⟩,hd,hg⟩,fun _ ↦ rfl⟩

end Germ

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Germ.slices
