module
public import S3xS3.Volume
public import Mathlib.Topology.IsLocalHomeomorph

/-! A holomorphic volume atlas from overlapping local parametrizations.
We do not require the parametrizations themselves to be injective. -/
@[expose] public section
noncomputable section
namespace S3xS3

open Set Filter Manifold
open scoped ContDiff Manifold Topology

variable {X : Type*} [TopologicalSpace X]

def jac (G : ComplexModel → ComplexModel) (z : ComplexModel) :=
  LinearMap.det (fderiv ℂ G z).toLinearMap

/-- A germ covering the identification of two points in the quotient. -/
def Change (F H : ComplexModel → X) (a b : ComplexModel → ℂ) (z w : ComplexModel) : Prop :=
  ∃ G : ComplexModel → ComplexModel, G z = w ∧ ContDiffAt ℂ ω G z ∧
    F =ᶠ[𝓝 z] H ∘ G ∧ a z = b w * jac G z

omit [TopologicalSpace X] in
theorem Change.trans {F G H : ComplexModel → X} {a b c : ComplexModel → ℂ}
    {x y z : ComplexModel} (h : Change F G a b x y) (k : Change G H b c y z) :
    Change F H a c x z := by
  obtain ⟨f,rfl,hf,h₁,h₂⟩ := h
  obtain ⟨g,rfl,hg,k₁,k₂⟩ := k
  refine ⟨g ∘ f,rfl,hg.comp x hf,h₁.trans (k₁.comp_tendsto hf.continuousAt),?_⟩
  rw [h₂,k₂,mul_assoc,jac,jac,jac,fderiv_comp x (hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp)),ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]

structure Presentation (ι : Type*) (X : Type*) [TopologicalSpace X] where
  domain : ι → Set ComplexModel
  param : ι → ComplexModel → X
  coeff : ι → ComplexModel → ℂ
  isOpen : ∀ i, IsOpen (domain i)
  local_map : ∀ i, IsLocalHomeomorphOn (param i) (domain i)
  cover : ∀ x, ∃ i z, z ∈ domain i ∧ param i z = x
  hol : ∀ i, ∀ z ∈ domain i, ContDiffAt ℂ ω (coeff i) z
  unit : ∀ i, ∀ z ∈ domain i, coeff i z ≠ 0
  compatible : ∀ i j, ∀ z ∈ domain i, ∀ w ∈ domain j,
    param i z = param j w → Change (param i) (param j) (coeff i) (coeff j) z w

namespace Presentation
variable {ι : Type*} (D : Presentation ι X)

theorem chart_exists (x : X) : ∃ i, ∃ e : OpenPartialHomeomorph X ComplexModel,
    x ∈ e.source ∧ e.target ⊆ D.domain i ∧ (e.symm : ComplexModel → X) = D.param i := by
  obtain ⟨i,z,hz,hx⟩ := D.cover x
  obtain ⟨e,he,h⟩ := D.local_map i z hz
  refine ⟨i,(e.restrOpen (D.domain i) (D.isOpen i)).symm,?_,?_,h.symm⟩
  · rw [← hx,h]
    exact (e.restrOpen (D.domain i) (D.isOpen i)).map_source ⟨he,hz⟩
  · exact fun _ hw => hw.2

def index (x : X) := (D.chart_exists x).choose
def chart (x : X) := (D.chart_exists x).choose_spec.choose

theorem chart_spec (x : X) : x ∈ (D.chart x).source ∧
    (D.chart x).target ⊆ D.domain (D.index x) ∧
    ((D.chart x).symm : ComplexModel → X) = D.param (D.index x) :=
  (D.chart_exists x).choose_spec.choose_spec

@[instance_reducible] def charts : ChartedSpace ComplexModel X where
  atlas := range D.chart
  chartAt := D.chart
  mem_chart_source x := (D.chart_spec x).1
  chart_mem_atlas x := ⟨x,rfl⟩

def weight (x : X) := D.coeff (D.index x)

/-- The local change in the given parametrizations agrees with the actual
preferred chart change as a germ. -/
theorem transition (p q : X) {z : ComplexModel} (hz : z ∈ (D.chart p).target)
    (hx : (D.chart p).symm z ∈ (D.chart q).source) :
    ContDiffAt ℂ ω (D.chart q ∘ (D.chart p).symm) z ∧
    D.weight p z = D.weight q (D.chart q ((D.chart p).symm z)) *
      jac (D.chart q ∘ (D.chart p).symm) z := by
  let w := D.chart q ((D.chart p).symm z)
  have hw : w ∈ (D.chart q).target := (D.chart q).map_source hx
  have h := D.compatible (D.index p) (D.index q) z ((D.chart_spec p).2.1 hz)
    w ((D.chart_spec q).2.1 hw)
  rw [← (D.chart_spec p).2.2,← (D.chart_spec q).2.2] at h
  obtain ⟨G,hG,hc,he,ha⟩ := h ((D.chart q).left_inv hx).symm
  have hw' : G z ∈ (D.chart q).target := hG.symm ▸ hw
  have he' : D.chart q ∘ (D.chart p).symm =ᶠ[𝓝 z] G := by
    filter_upwards [he,hc.continuousAt.eventually ((D.chart q).open_target.eventually_mem hw')]
      with t ht ht'
    rw [Function.comp_apply,ht,Function.comp_apply,(D.chart q).right_inv ht']
  refine ⟨hc.congr_of_eventuallyEq he',?_⟩
  rw [jac,he'.fderiv_eq]
  exact ha


theorem manifold : letI := D.charts; IsManifold I ω X := by
  let := D.charts
  apply isManifold_of_contDiffOn
  rintro e e' ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  exact (D.transition p q hz.1.1 hz.1.2).1.contDiffWithinAt

theorem volume : letI := D.charts; letI := D.manifold; HasTrivialCanonicalBundle X := by
  let := D.charts
  let := D.manifold
  apply hasTrivialCanonicalBundle_of_jacobianCocycle D.weight
  · intro p z hz
    exact (D.hol _ z ((D.chart_spec p).2.1 hz.2)).contDiffWithinAt
  · intro p z hz
    exact D.unit _ z ((D.chart_spec p).2.1 hz.2)
  · intro p q z hz hx
    exact (D.transition p q hz.2 hx.1).2

include D in
theorem exists_atlas : ∃ (_ : ChartedSpace ComplexModel X) (_ : IsManifold I ω X),
    HasTrivialCanonicalBundle X := ⟨D.charts,D.manifold,D.volume⟩

end Presentation

/-- A local homeomorphism in an open parametrizing domain also works
when the parameter map is extended arbitrarily outside the domain. -/
theorem local_of_restrict {Y : Type*} [TopologicalSpace Y] {s : Set Y} (hs : IsOpen s)
    {F : Y → X} (hF : IsLocalHomeomorph (fun z : s => F z)) : IsLocalHomeomorphOn F s := by
  have h : IsLocalHomeomorphOn (F ∘ (Subtype.val : s → Y)) univ := hF.isLocalHomeomorphOn
  have hm := h.of_comp_right hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  simpa only [image_univ, Subtype.range_val] using hm

omit [TopologicalSpace X] in
theorem Change.map {Y : Type*} (k : X → Y) {F G : ComplexModel → X}
    {a b : ComplexModel → ℂ} {x y : ComplexModel} (h : Change F G a b x y) :
    Change (k ∘ F) (k ∘ G) a b x y := by
  obtain ⟨g,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨g,h₁,h₂,h₃.mono fun _ he => congrArg k he,h₄⟩

omit [TopologicalSpace X] in
theorem Change.refl (F : ComplexModel → X) (a : ComplexModel → ℂ) (z) :
    Change F F a a z z := by
  refine ⟨id,rfl,contDiffAt_id,EventuallyEq.rfl,?_⟩
  simp [jac]

end S3xS3
