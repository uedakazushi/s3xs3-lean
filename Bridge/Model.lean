module
public import Translation

/-! The global Hausdorff analytic volume atlas and its dense regular locus. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

namespace Six
variable (S : Six)

def interiorSet := {x : ComplexModel | x ∈ tube U ∧ S.baseX (S.uniform x) ≠ 0}

theorem interior_open : IsOpen S.interiorSet := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem ((tube_open isOpen_upperHalfPlaneSet).mem_nhds hx.1)
    ((S.baseX_continuous.continuousAt.comp
      (S.uniform_local.continuousAt hx.1)).eventually_ne hx.2)

theorem interior_nonempty : S.interiorSet.Nonempty := by
  obtain ⟨z,hz⟩ := S.M.base.hits (w := 1) (by change Belyi.D.eval 1 ≠ 0; norm_num [Belyi.D])
  have ht : triple z 0 0 ∈ tube U := coe_mem z
  exact ⟨_,ht,by rw [S.uniform_base ht,triple₀,Sheet.coord_coe,hz]; exact one_ne_zero⟩

def bulk : S.Located none where
  P := {
    domain := S.interiorSet
    live := univ
    param := S.uniform
    coeff := S.dens
    isOpen := S.interior_open
    live_open := isOpen_univ
    dense _ _ := .of_forall fun _ => trivial
    hol _ h := S.regularAtlas.hol () _ h.1
    unit _ h := S.regularAtlas.unit () _ h.1
  }
  base := S.baseX ∘ S.uniform
  continuousAt _ hx := S.baseX_continuous.continuousAt.comp (S.uniform_local.continuousAt hx.1)
  fits _ h _ := S.fits_uniform h.1
  nonzero _ h _ := h.2
  onLive _ _ _ := rfl
  boundary _ _ h := False.elim (h trivial)

theorem bulk_left {e} (C : S.Located e) : S.bulk.P.Compatible C.P :=
  fun _ hx _ hy h => S.bulk.live_transition C hx hy h trivial

theorem bulk_right {e} (C : S.Located e) : C.P.Compatible S.bulk.P :=
  fun _ hx _ hy h => C.live_transition S.bulk hx hy h (C.live_left _ hx hy h trivial)

abbrev ChartIndex := Option (Σ e, (S.fills e).I)

instance fill_finite (e) : Finite (S.fills e).I := (S.fills e).finite
instance indices_finite : Finite S.ChartIndex := by unfold ChartIndex; infer_instance

def tag : S.ChartIndex → EndIndex
  | none => none
  | some ⟨e,_⟩ => e

def location : (i : S.ChartIndex) → S.Located (S.tag i)
  | none => S.bulk
  | some ⟨e,i⟩ => (S.fills e).chart i

def piece (i) := (S.location i).P

theorem piece_compatible (i j : S.ChartIndex) : (S.piece i).Compatible (S.piece j) := by
  cases i with
  | none => exact S.bulk_left (S.location j)
  | some i =>
    cases j with
    | none => exact S.bulk_right (S.location (some i))
    | some j =>
      obtain ⟨e,i⟩ := i
      obtain ⟨d,j⟩ := j
      by_cases h : e = d
      · subst d
        exact (S.fills e).compatible i j
      · exact ((S.fills e).chart i).compatible ((S.fills d).chart j) h

theorem piece_separated (i) : (S.piece i).Separated := by
  cases i with
  | none =>
    intro x hx
    exact Patch.separated_of_local (local_singleton S.uniform_local hx.1)
  | some i => exact (S.fills i.1).separated i.2

def glue : Gluing S.ChartIndex S.Regular where
  patch := S.piece
  separated := S.piece_separated
  compatible := S.piece_compatible
  inhabited := ⟨none,S.interior_nonempty⟩

abbrev Model := S.glue.Space

theorem model_hausdorff : T2Space S.Model := S.glue.hausdorff
theorem model_second_countable : SecondCountableTopology S.Model := S.glue.secondCountable

theorem model_atlas :
    ∃ (_ : ChartedSpace ComplexModel S.Model) (_ : IsManifold S3xS3.I ω S.Model),
      HasTrivialCanonicalBundle S.Model := S.glue.volume_atlas

def embed (x : S.Regular) := S.glue.param none (S.uniform_surj x).choose

theorem embed_param {i : S.ChartIndex} {x} (hx : x ∈ (S.piece i).domain)
    (hl : x ∈ (S.piece i).live) :
    S.embed ((S.piece i).param x) = S.glue.param i x := by
  let w := (S.piece i).param x
  let y := (S.uniform_surj w).choose
  obtain ⟨hy,he⟩ := (S.uniform_surj w).choose_spec
  have hb : y ∈ S.interiorSet := ⟨hy,by
    rw [show S.uniform y = w from he]
    exact (S.location i).nonzero _ hx hl⟩
  change S.glue.param none y = _
  exact (S.glue.param_eq hb hx).mpr (Patch.Over.meets ⟨trivial,hl,he⟩)

theorem embed_uniform {x} (hx : x ∈ S.interiorSet) :
    S.embed (S.uniform x) = S.glue.param none x :=
  S.embed_param (i := none) hx trivial

theorem embed_inj : InjOn S.embed {x | S.baseX x ≠ 0} := by
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := S.uniform_surj x
  obtain ⟨q,hq,rfl⟩ := S.uniform_surj y
  have hp' : p ∈ S.interiorSet := ⟨hp,hx⟩
  have hq' : q ∈ S.interiorSet := ⟨hq,hy⟩
  rw [S.embed_uniform hp',S.embed_uniform hq'] at he
  have hh := (S.glue.param_eq hp' hq').mp he
  exact hh.eq (S.uniform_local.continuousAt hp) (S.uniform_local.continuousAt hq)

theorem embed_cont {x} (hx : S.baseX x ≠ 0) : ContinuousAt S.embed x := by
  obtain ⟨p,hp,rfl⟩ := S.uniform_surj x
  have hp' : p ∈ S.interiorSet := ⟨hp,hx⟩
  rw [ContinuousAt,← S.uniform_local.map_nhds_eq hp,tendsto_map'_iff, S.embed_uniform hp']
  exact ((S.glue.param_local none).continuousAt hp').tendsto.congr'
    ((S.interior_open.eventually_mem hp').mono fun _ h => (S.embed_uniform h).symm)

theorem closed_of_cover (s : Set S.Model) (hs : IsClosed s)
    (h : ∀ x : S.Regular, S.baseX x ≠ 0 → S.embed x ∈ s) : s = univ := by
  apply S.glue.dense_live _ hs
  intro i x hx hl
  rw [← S.embed_param hx hl]
  exact h _ ((S.location i).nonzero _ hx hl)


def coreSet := {x : S.Regular | S.baseX x ≠ 0}

theorem core_open : IsOpen S.coreSet := isOpen_ne_fun S.baseX_continuous continuous_const

theorem embed_local : IsLocalHomeomorphOn S.embed S.coreSet := by
  have h : IsLocalHomeomorphOn (S.embed ∘ S.uniform) S.interiorSet := by
    intro x hx
    have he : S.embed ∘ S.uniform =ᶠ[𝓝 x] S.glue.param none :=
      (S.interior_open.eventually_mem hx).mono fun _ hy => S.embed_uniform hy
    exact local_congr he (local_singleton (S.glue.param_local none) hx) _ rfl
  apply (h.of_comp_right (S.uniform_local.mono fun _ hm => hm.1)).mono
  intro x hx
  obtain ⟨y,hy,rfl⟩ := S.uniform_surj x
  exact ⟨y,⟨hy,hx⟩,rfl⟩

def coreMap (x : S.coreSet) := S.embed x.val

theorem core_openEmbedding : Topology.IsOpenEmbedding S.coreMap := by
  have hl : IsLocalHomeomorphOn S.coreMap univ :=
    S.embed_local.comp S.core_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun p _ => p.property)
  exact (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hl).isOpenEmbedding_of_injective
    fun x y he => Subtype.ext (S.embed_inj x.property y.property he)

theorem core_dense : DenseRange S.coreMap := by
  have hc := S.closed_of_cover _ (isClosed_closure (s := range S.coreMap))
    (fun x hx => subset_closure ⟨⟨x,hx⟩,rfl⟩)
  exact fun x => by rw [hc]; trivial

theorem compact_end (e : EndIndex) : ∃ K : Set S.Model, IsCompact K ∧
    ∀ᶠ t in 𝓝 (S.centre e), ∀ x : S.Regular, S.baseX x ≠ 0 → S.readBase e x = t →
      S.embed x ∈ K := by
  obtain ⟨C,hC,hc⟩ := (S.fills e).compact
  let a := fun i : (S.fills e).I => (some ⟨e,i⟩ : S.ChartIndex)
  refine ⟨⋃ i, S.glue.param (a i) '' C i,isCompact_iUnion (fun i =>
    S.glue.compact_image (hC i).1 (hC i).2),?_⟩
  filter_upwards [hc] with t ht x hx he
  obtain ⟨i,z,hz,hl,rfl⟩ := ht x hx he
  exact mem_iUnion.mpr ⟨i,z,hz,(S.embed_param (i := a i) ((hC i).2 hz) hl).symm⟩

end Six

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.model_hausdorff
#print axioms S3xS3.Analysis.Six.model_second_countable
#print axioms S3xS3.Analysis.Six.model_atlas
#print axioms S3xS3.Analysis.Six.core_openEmbedding
#print axioms S3xS3.Analysis.Six.core_dense
#print axioms S3xS3.Analysis.Six.compact_end
