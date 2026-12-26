module
public import CompactSlices
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Ambient equivalence of germs along a compact set and its propagation along a path. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open Wikipedia.SmoothSixDPoincare NoExoticSixSphere
namespace Germ
variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
variable {F G Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace Y] [ChartedSpace G Y]

variable (J) in
def Related (K : Set X) (f g : X → Y) : Prop :=
  ∃ D : Y ≃ₘ⟮J,J⟯ Y, ∀ x ∈ K, ∀ᶠ z in 𝓝 x, D (f z) = g z

variable {K : Set X} {f g k : X → Y}

theorem Related.refl (J : ModelWithCorners ℝ F G) (K : Set X) (f : X → Y) : Related J K f f :=
  ⟨Diffeomorph.refl J Y ∞,fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl⟩

theorem Related.symm (h : Related J K f g) : Related J K g f := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D.symm,fun x hx ↦ ?_⟩
  filter_upwards [hD x hx] with y hy
  rw [← hy,D.symm_apply_apply]

theorem Related.trans (h : Related J K f g) (h' : Related J K g k) : Related J K f k := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨E,hE⟩ := h'
  refine ⟨D.trans E,fun x hx ↦ ?_⟩
  filter_upwards [hD x hx,hE x hx] with y hy hy'
  exact (congrArg E hy).trans hy'

theorem Related.of_eq (h : ∀ x ∈ K, f =ᶠ[𝓝 x] g) : Related J K f g :=
  ⟨Diffeomorph.refl J Y ∞,h⟩

theorem endpoints (p : ℝ → X → Y)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 t, Related J K (p t) (p u)) :
    Related J K (p 0) (p 1) := by
  let A := {t | Related J K (p 0) (p t)}
  have hU {t} (ht : t ∈ Icc (0:ℝ) 1) (ha : t ∈ A) : t ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr ((h t ht).mono fun _ hu ↦ Related.trans ha hu)
  have hV {t} (ht : t ∈ Icc (0:ℝ) 1) (ha : t ∉ A) : t ∈ interior Aᶜ :=
    mem_interior_iff_mem_nhds.mpr ((h t ht).mono fun _ hu hb ↦ ha (Related.trans hb hu.symm))
  have hc : Icc (0:ℝ) 1 ⊆ interior A ∪ interior Aᶜ := by
    intro t ht
    by_cases ha : t ∈ A
    · exact Or.inl (hU ht ha)
    · exact Or.inr (hV ht ha)
  by_contra hn
  have h₀ := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨x,_,h₁x,h₂x⟩ := isPreconnected_Icc _ _ isOpen_interior isOpen_interior hc
    ⟨0,h₀,hU h₀ (Related.refl J K (p 0))⟩ ⟨1,h₁,hV h₁ hn⟩
  exact (interior_subset h₂x) (interior_subset h₁x)


variable [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ Y]
  [T2Space Y] [CompactSpace Y] [Nonempty Y]

theorem extend_near {p : ℝ × X → Y} {s : ℝ} (hK : IsCompact K)
    (Φ : PartialDiffeomorph I J X Y ∞) (hsub : K ⊆ Φ.source)
    (he : ∀ x, Φ x = p (s,x))
    (hp : ∀ x ∈ Φ.source, ∀ᶠ q in 𝓝 (s,x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) J ∞ p q) :
    ∀ᶠ t in 𝓝 s, Related J K (fun x ↦ p (s,x)) (fun x ↦ p (t,x)) := by
  classical
  have hc := hK.image_of_continuousOn (Φ.contMDiffOn.continuousOn.mono hsub)
  have hd : Disjoint Φ.targetᶜ (Φ '' K) :=
    disjoint_left.mpr (by rintro _ hy ⟨x,hx,rfl⟩; exact hy (Φ.map_source (hsub hx)))
  obtain ⟨β,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed J
    Φ.open_target.isClosed_compl hc.isClosed hd (n := ⊤)
  let b : ℝ × Y → ℝ := fun z ↦ s + β z.2 * (z.1 - s)
  have hb : ContMDiff ((𝓘(ℝ,ℝ)).prod J) 𝓘(ℝ,ℝ) ∞ b := by
    have hβ : ContMDiff J 𝓘(ℝ,ℝ) ∞ β := β.contMDiff
    have h₁ : ContMDiff ((𝓘(ℝ,ℝ)).prod J) 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ × Y ↦ s) :=
      contMDiff_const
    have h₂ : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ z.1 * z.2) := by fun_prop
    exact h₁.add (h₂.contMDiff.comp
      ((hβ.comp contMDiff_snd).prodMk_space (contMDiff_fst.sub h₁)))
  let c : ℝ × Y → ℝ × X := fun z ↦ (b z,Φ.symm z.2)
  let H (z : ℝ × Y) : Y := if z.2 ∈ Φ.target then p (c z) else z.2
  have hbase (z : ℝ × Y) (hz : b z = s) : H z = z.2 := by
    by_cases hy : z.2 ∈ Φ.target
    · simp only [H,ite_eq_left hy,c,hz,← he]
      exact Φ.right_inv hy
    · exact ite_eq_right hy
  have hbs (y : Y) : b (s,y) = s := by simp [b]
  have hH (y : Y) : ∀ᶠ z in 𝓝 (s,y), ContMDiffAt ((𝓘(ℝ,ℝ)).prod J) J ∞ H z := by
    by_cases hy : y ∈ Φ.target
    · have hT : ∀ᶠ z : ℝ × Y in 𝓝 (s,y), z.2 ∈ Φ.target :=
        continuousAt_snd.eventually (Φ.open_target.mem_nhds hy)
      have hC : ∀ᶠ z in 𝓝 (s,y), ContMDiffAt ((𝓘(ℝ,ℝ)).prod J) ((𝓘(ℝ,ℝ)).prod I) ∞ c z := by
        filter_upwards [hT] with z hz
        exact (hb z).prodMk ((Φ.contMDiffOn_invFun.contMDiffAt
          (Φ.open_target.mem_nhds hz)).comp z contMDiffAt_snd)
      have hcp : ∀ᶠ q in 𝓝 (c (s,y)), ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) J ∞ p q := by
        simp only [c,hbs]
        exact hp _ (Φ.map_target hy)
      filter_upwards [eventually_eventually_nhds.mpr hT,hC,
        hC.self_of_nhds.continuousAt.eventually hcp] with z hz hz' hpc
      exact (hpc.comp z hz').congr_of_eventuallyEq (hz.mono fun _ hu ↦ ite_eq_left hu)
    · have hz : ∀ᶠ y' in 𝓝 y, β y' = 0 := h₀.filter_mono (nhds_le_nhdsSet hy)
      have hEq : H =ᶠ[𝓝 (s,y)] Prod.snd := by
        filter_upwards [continuousAt_snd.eventually hz] with z hz'
        exact hbase z (by simp [b,hz'])
      exact (eventually_eventuallyEq_nhds.mpr hEq).mono fun _ h ↦
        contMDiffAt_snd.congr_of_eventuallyEq h
  filter_upwards [slices hH (fun y ↦ hbase (s,y) (hbs y))] with t ht
  obtain ⟨D,hD⟩ := ht
  refine ⟨D,fun x hx ↦ ?_⟩
  have ht₁ : ∀ᶠ y in 𝓝 (Φ x), β y = 1 := h₁.filter_mono (nhds_le_nhdsSet (mem_image_of_mem Φ hx))
  have hmn := Φ.open_source.mem_nhds (hsub hx)
  filter_upwards [hmn,(Φ.contMDiffOn.contMDiffAt hmn).continuousAt.eventually ht₁] with u hu hu'
  rw [← he,hD]
  have hcu : c (t,Φ u) = (t,u) := by
    apply Prod.ext
    · change s + β (Φ u) * (t - s) = t
      rw [hu',one_mul,add_sub_cancel]
    · exact Φ.left_inv hu
  exact (ite_eq_left (Φ.map_source hu)).trans (congrArg p hcu)


theorem deform [Nonempty X] {p : ℝ × X → Y} (hK : IsCompact K)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K,
      ∀ᶠ q in 𝓝 (t,x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) J ∞ p q)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, InjOn (fun x ↦ p (t,x)) K)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, IsLocalDiffeomorphAt I J ∞ (fun y ↦ p (t,y)) x) :
    Related J K (fun x ↦ p (0,x)) (fun x ↦ p (1,x)) := by
  apply endpoints (fun t x ↦ p (t,x))
  intro t ht
  let U := (fun x ↦ (t,x)) ⁻¹' interior {q | ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) J ∞ p q}
  have ho : IsOpen U := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  have hsub : K ⊆ U := fun x hx ↦ mem_interior_iff_mem_nhds.mpr (hs t ht x hx)
  obtain ⟨Φ,hΦ,hU,he⟩ := exists_partialDiffeomorph_near_compact hK (hi t ht) (hl t ht) ho hsub
  exact extend_near hK Φ hΦ (congrFun he) (fun x hx ↦ mem_interior_iff_mem_nhds.mp (hU hx))

end Germ

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Germ.endpoints
#print axioms S3xS3.Analysis.Germ.extend_near
#print axioms S3xS3.Analysis.Germ.deform
