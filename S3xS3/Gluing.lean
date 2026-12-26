module
public import S3xS3.Patch

/-! A Hausdorff complex threefold from the closed regular overlap relation. -/
@[expose] public section
noncomputable section
namespace S3xS3
open Set Filter
open scoped ContDiff Topology

open Topology

structure Gluing (ι R : Type*) where
  patch : ι → Patch R
  separated : ∀ i, (patch i).Separated
  compatible : ∀ i j, (patch i).Compatible (patch j)
  inhabited : ∃ i, (patch i).domain.Nonempty

namespace Gluing
variable {ι R : Type*} (D : Gluing ι R)

abbrev Source := Σ i, (D.patch i).domain

def relation : Setoid D.Source where
  r a b := (D.patch a.1).Meets (D.patch b.1) a.2.val b.2.val
  iseqv := ⟨fun a => Patch.meets_self a.2.property,fun h => h.symm,
    fun {a b c} h h' => Patch.Meets.trans (D.compatible a.1 b.1) (D.compatible b.1 c.1)
      a.2.property b.2.property c.2.property h h'⟩

abbrev Space := Quotient D.relation

def project : D.Source → D.Space := Quotient.mk _

def inc (i : ι) (x : (D.patch i).domain) : D.Space := D.project ⟨i,x⟩

theorem inc_eq {i j} {x : (D.patch i).domain} {y : (D.patch j).domain} :
    D.inc i x = D.inc j y ↔ (D.patch i).Meets (D.patch j) x.val y.val :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := D.relation) (a := ⟨i,x⟩) (b := ⟨j,y⟩) h⟩

theorem inc_continuous (i : ι) : Continuous (D.inc i) :=
  (continuous_quotient_mk' (s := D.relation)).comp continuous_sigmaMk

theorem space_cover (x : D.Space) : ∃ i z, D.inc i z = x := by
  obtain ⟨⟨i,z⟩,rfl⟩ := Quotient.mk_surjective x
  exact ⟨i,z,rfl⟩

theorem open_iff (s : Set D.Space) : IsOpen s ↔ ∀ i, IsOpen (D.inc i ⁻¹' s) :=
  (isQuotientMap_quotient_mk' (s := D.relation)).isOpen_preimage.symm.trans isOpen_sigma_iff

theorem inc_open (i) : IsOpenMap (D.inc i) := by
  intro s hs
  rw [D.open_iff]
  intro j
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x,hx,hxy⟩
  have h := D.compatible j i _ y.property _ x.property (D.inc_eq.mp hxy.symm)
  obtain ⟨g,hg,hg',hm,_⟩ := h.germ y.property
  have hh : ∀ᶠ z in 𝓝 y.val, g z ∈ (Subtype.val '' s : Set ComplexModel) :=
    hg'.continuousAt.eventually (((D.patch i).isOpen.isOpenMap_subtype_val _ hs).eventually_mem
      ⟨x,hx,hg.symm⟩)
  refine mem_of_superset ((continuous_subtype_val.tendsto y).eventually (hm.and hh)) ?_
  rintro z ⟨hz,u,hu,he⟩
  change (D.patch j).Meets (D.patch i) z.val (g z.val) at hz
  rw [← he] at hz
  exact ⟨u,hu,D.inc_eq.mpr hz.symm⟩

theorem project_open : IsOpenQuotientMap D.project := by
  refine ⟨Quotient.mk_surjective,continuous_quotient_mk',?_⟩
  intro s hs
  have he : D.project '' s = ⋃ i, D.inc i '' (@Sigma.mk ι (fun k => ↥(D.patch k).domain) i ⁻¹' s) := by
    ext z
    simp only [mem_iUnion,mem_image,mem_preimage]
    exact ⟨fun ⟨⟨i,x⟩,hx,h⟩ => ⟨i,x,hx,h⟩,fun ⟨i,x,hx,h⟩ => ⟨⟨i,x⟩,hx,h⟩⟩
  rw [he]
  exact isOpen_iUnion fun i => D.inc_open i _ (hs.preimage continuous_sigmaMk)

instance hausdorff : T2Space D.Space := by
  rw [t2Space_iff_of_isOpenQuotientMap D.project_open,← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ h
  let f := Prod.map (@Sigma.mk ι (fun k => ↥(D.patch k).domain) i : (D.patch i).domain → D.Source)
    (@Sigma.mk ι (fun k => ↥(D.patch k).domain) j : (D.patch j).domain → D.Source)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk
  let g : (D.patch i).domain × (D.patch j).domain → Pair3 :=
    Prod.map Subtype.val Subtype.val
  have hg : Continuous g := continuous_subtype_val.prodMap continuous_subtype_val
  have hs := ((D.patch i).meets_closed (D.patch j)).isOpen_compl.preimage hg
  have hx : (x,y) ∈ g ⁻¹' {p : Pair3 | (D.patch i).Meets (D.patch j) p.1 p.2}ᶜ :=
    fun he => h (D.inc_eq.mpr he)
  change _ ∈ 𝓝 (f (x,y))
  rw [← hf.map_nhds_eq,mem_map]
  exact mem_of_superset (hs.mem_nhds hx) fun p hp he => hp (D.inc_eq.mp he)

instance secondCountable [Countable ι] : SecondCountableTopology D.Space :=
  D.project_open.secondCountableTopology

theorem inc_local (i : ι) : IsLocalHomeomorph (D.inc i) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨s,hs,h⟩ := (D.separated i).local_inj x.property
  obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp ((continuous_subtype_val.tendsto x) hs)
  refine ⟨t,ho.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((D.inc_continuous i).comp continuous_subtype_val) ?_
    ((D.inc_open i).comp ho.isOpenMap_subtype_val)⟩
  exact fun u v huv => Subtype.ext (Subtype.ext
    (h _ (ht u.property) _ (ht v.property) (D.inc_eq.mp huv)))


theorem nonempty : Nonempty D.Space := by
  obtain ⟨i,x,hx⟩ := D.inhabited
  exact ⟨D.inc i ⟨x,hx⟩⟩

open Classical in
def param (i : ι) (x : ComplexModel) : D.Space :=
  if hx : x ∈ (D.patch i).domain then D.inc i ⟨x,hx⟩ else D.nonempty.some

theorem param_eq_inc {i : ι} {x} (hx : x ∈ (D.patch i).domain) :
    D.param i x = D.inc i ⟨x,hx⟩ := by simp [param,hx]

theorem param_eq {i j : ι} {x y} (hx : x ∈ (D.patch i).domain)
    (hy : y ∈ (D.patch j).domain) :
    D.param i x = D.param j y ↔ (D.patch i).Meets (D.patch j) x y := by
  rw [D.param_eq_inc hx,D.param_eq_inc hy,D.inc_eq]

theorem param_local (i) : IsLocalHomeomorphOn (D.param i) (D.patch i).domain := by
  apply local_of_restrict (D.patch i).isOpen
  rw [show (fun x : (D.patch i).domain => D.param i x) = D.inc i from
    funext fun x => D.param_eq_inc x.property]
  exact D.inc_local i

theorem param_cover (x : D.Space) : ∃ i z, z ∈ (D.patch i).domain ∧ D.param i z = x := by
  obtain ⟨i,z,rfl⟩ := D.space_cover x
  exact ⟨i,z,z.property,D.param_eq_inc z.property⟩

theorem change (i j) {x y} (hx : x ∈ (D.patch i).domain)
    (hy : y ∈ (D.patch j).domain) (he : D.param i x = D.param j y) :
    Change (D.param i) (D.param j) (D.patch i).coeff (D.patch j).coeff x y := by
  obtain ⟨g,rfl,hg,hm,ha⟩ :=
    (D.compatible i j x hx y hy ((D.param_eq hx hy).mp he)).germ hx
  refine ⟨g,rfl,hg,?_,ha⟩
  filter_upwards [hm,(D.patch i).isOpen.eventually_mem hx,
    hg.continuousAt.eventually ((D.patch j).isOpen.eventually_mem hy)] with z hz hi hj
  exact (D.param_eq hi hj).mpr hz

def atlas : Presentation ι D.Space where
  domain i := (D.patch i).domain
  param := D.param
  coeff i := (D.patch i).coeff
  isOpen i := (D.patch i).isOpen
  local_map := D.param_local
  cover := D.param_cover
  hol i := (D.patch i).hol
  unit i := (D.patch i).unit
  compatible i j _ hx _ hy := D.change i j hx hy

theorem volume_atlas :
    ∃ (_ : ChartedSpace ComplexModel D.Space) (_ : IsManifold S3xS3.I ω D.Space),
      HasTrivialCanonicalBundle D.Space := D.atlas.exists_atlas

theorem dense_live (s : Set D.Space) (hs : IsClosed s)
    (h : ∀ i x, x ∈ (D.patch i).domain → x ∈ (D.patch i).live → D.param i x ∈ s) :
    s = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,z,hz,rfl⟩ := D.param_cover x
  refine hs.mem_of_frequently_of_tendsto ?_ ((D.param_local i).continuousAt hz).tendsto
  exact ((D.patch i).dense _ hz).mp (((D.patch i).isOpen.eventually_mem hz).mono
    fun u hu hlu => h i u hu hlu)

theorem compact_image {i} {s : Set ComplexModel} (hs : IsCompact s)
    (h : s ⊆ (D.patch i).domain) : IsCompact (D.param i '' s) :=
  hs.image_of_continuousOn ((D.param_local i).continuousOn.mono h)

end Gluing

end S3xS3
