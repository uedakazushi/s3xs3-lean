module
public import S3xS3.ChartChange

/-! Gluing across a dense open set by the closure of the regular overlap relation. -/
@[expose] public section
noncomputable section
namespace S3xS3
open Set Filter
open scoped ContDiff Topology

abbrev Pair3 := ComplexModel × ComplexModel

/-- The coordinates of the ambient space are retained at the missing points.
The parametrization is used only on the live part of the patch. -/
structure Patch (R : Type*) where
  domain : Set ComplexModel
  live : Set ComplexModel
  param : ComplexModel → R
  coeff : ComplexModel → ℂ
  isOpen : IsOpen domain
  live_open : IsOpen live
  dense : ∀ x ∈ domain, ∃ᶠ z in 𝓝 x, z ∈ live
  hol : ∀ x ∈ domain, ContDiffAt ℂ ω coeff x
  unit : ∀ x ∈ domain, coeff x ≠ 0

namespace Patch

variable {R : Type*} (P Q : Patch R)

/-- Identifications before taking a closure, with both parameters live. -/
def Over (p : Pair3) : Prop := p.1 ∈ P.live ∧ p.2 ∈ Q.live ∧ P.param p.1 = Q.param p.2

def Meets (x y : ComplexModel) : Prop := ∃ᶠ p in 𝓝 (x,y), P.Over Q p

/-- Single-valued continuation, required in just the forward direction. -/
def Continues (x y : ComplexModel) : Prop :=
  ∃ g : ComplexModel → ComplexModel, g x = y ∧ ContinuousAt g x ∧
    ∀ᶠ z in 𝓝 x, z ∈ P.live → P.Over Q (z,g z)

/-- A change preserving both the map on the dense part and the volume. -/
def Transition (x y : ComplexModel) : Prop :=
  ∃ g : ComplexModel → ComplexModel, g x = y ∧ ContDiffAt ℂ ω g x ∧
    (∀ᶠ z in 𝓝 x, z ∈ P.live → P.Over Q (z,g z)) ∧ P.coeff x = Q.coeff y * jac g x

def Compatible : Prop :=
  ∀ x ∈ P.domain, ∀ y ∈ Q.domain, P.Meets Q x y → P.Transition Q x y

def Separated : Prop :=
  ∀ x ∈ P.domain, ∀ᶠ p in 𝓝 (x,x), P.Over P p → p.1 = p.2

theorem meets_closed : IsClosed {p : Pair3 | P.Meets Q p.1 p.2} := by
  convert! (isClosed_closure (s := {p : Pair3 | P.Over Q p})) using 1
  ext p
  exact mem_closure_iff_frequently.symm

variable {P Q} {A : Patch R} {x y z : ComplexModel}

theorem Over.meets (h : P.Over Q (x,y)) : P.Meets Q x y := by
  intro hn
  exact hn.self_of_nhds h

theorem Meets.symm (h : P.Meets Q x y) : Q.Meets P y x :=
  (continuous_swap.tendsto (x,y)).frequently (h.mono fun _ hp => ⟨hp.2.1,hp.1,hp.2.2.symm⟩)

theorem Meets.eq [TopologicalSpace R] [T2Space R] (h : P.Meets Q x y)
    (hp : ContinuousAt P.param x) (hq : ContinuousAt Q.param y) :
    P.param x = Q.param y :=
  tendsto_nhds_unique_of_frequently_eq (hp.tendsto.comp (continuous_fst.tendsto (x,y)))
    (hq.tendsto.comp (continuous_snd.tendsto (x,y))) (h.mono fun _ h' => h'.2.2)

theorem Continues.meets (h : P.Continues Q x y) (hx : x ∈ P.domain) : P.Meets Q x y := by
  obtain ⟨g,rfl,hg,he⟩ := h
  exact (continuousAt_id.prodMk hg).tendsto.frequently ((P.dense x hx).mp he)

theorem Continues.trans (h : P.Continues Q x y) (h' : Q.Continues A y z) :
    P.Continues A x z := by
  obtain ⟨g,rfl,hg,he⟩ := h
  obtain ⟨f,rfl,hf,hf'⟩ := h'
  refine ⟨f ∘ g,rfl,hf.comp hg,?_⟩
  filter_upwards [he,hg.eventually hf'] with u hu hu' hl
  have h₁ := hu hl
  have h₂ := hu' h₁.2.1
  exact ⟨hl,h₂.2.1,h₁.2.2.trans h₂.2.2⟩

theorem Transition.continues (h : P.Transition Q x y) : P.Continues Q x y := by
  obtain ⟨g,rfl,hg,he,_⟩ := h
  exact ⟨g,rfl,hg.continuousAt,he⟩

theorem Transition.germ (h : P.Transition Q x y) (hx : x ∈ P.domain) :
    ∃ g : ComplexModel → ComplexModel, g x = y ∧ ContDiffAt ℂ ω g x ∧
      (∀ᶠ z in 𝓝 x, P.Meets Q z (g z)) ∧ P.coeff x = Q.coeff y * jac g x := by
  obtain ⟨g,rfl,hg,he,ha⟩ := h
  refine ⟨g,rfl,hg,?_,ha⟩
  filter_upwards [P.isOpen.eventually_mem hx,he.eventually_nhds,hg.eventually (by simp)]
    with z hz he' hg'
  exact Continues.meets ⟨g,rfl,hg'.continuousAt,he'⟩ hz

theorem meets_self (hx : x ∈ P.domain) : P.Meets P x x :=
  Continues.meets ⟨id,rfl,continuousAt_id,Eventually.of_forall fun _ h => ⟨h,h,rfl⟩⟩ hx

theorem Meets.trans (hp : P.Compatible Q) (hq : Q.Compatible A)
    (hx : x ∈ P.domain) (hy : y ∈ Q.domain) (hz : z ∈ A.domain)
    (h : P.Meets Q x y) (h' : Q.Meets A y z) : P.Meets A x z :=
  ((hp _ hx _ hy h).continues.trans (hq _ hy _ hz h').continues).meets hx

theorem Separated.local_inj (h : P.Separated) (hx : x ∈ P.domain) :
    ∃ s ∈ 𝓝 x, ∀ u ∈ s, ∀ v ∈ s, P.Meets P u v → u = v := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp (h x hx)
  obtain ⟨i,hi,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  refine ⟨i,ho.mem_nhds hx',fun u hu v hv huv => ?_⟩
  refine tendsto_nhds_unique_of_frequently_eq (continuous_fst.tendsto (u,v))
    (continuous_snd.tendsto (u,v)) (huv.mp ?_)
  filter_upwards [(ho.prod ho).eventually_mem (show (u,v) ∈ i ×ˢ i from ⟨hu,hv⟩)] with p hp
  exact hst (show p ∈ s ×ˢ t from ⟨(hi hp.1).1,(hi hp.2).2⟩)

theorem separated_of_local {x : ComplexModel} [TopologicalSpace R]
    (h : IsLocalHomeomorphOn P.param {x}) :
    ∀ᶠ p in 𝓝 (x,x), P.Over P p → p.1 = p.2 := by
  obtain ⟨e,he,hg⟩ := h x rfl
  filter_upwards [(e.open_source.prod e.open_source).eventually_mem
    (show (x,x) ∈ e.source ×ˢ e.source from ⟨he,he⟩)] with p hp h
  exact e.injOn hp.1 hp.2 (by rw [← hg]; exact h.2.2)

theorem transition_of_change (hy : y ∈ Q.live)
    (h : Change P.param Q.param P.coeff Q.coeff x y) : P.Transition Q x y := by
  obtain ⟨g,rfl,hg,he,ha⟩ := h
  refine ⟨g,rfl,hg,?_,ha⟩
  filter_upwards [he,hg.continuousAt.eventually (Q.live_open.eventually_mem hy)] with u hu hu' hl
  exact ⟨hl,hu',hu⟩


theorem jac_continuousAt {f : ComplexModel → ComplexModel} (hf : ContDiffAt ℂ ω f x) :
    ContinuousAt (jac f) x :=
  ContinuousLinearMap.continuous_det.continuousAt.comp (hf.continuousAt_fderiv (by simp))

variable [TopologicalSpace R]

/-- On a live overlap, any lift of the same identification has the right
Jacobian, by local injectivity of the second parametrization. -/
theorem volume_of_germ {g : ComplexModel → ComplexModel} (hg : ContinuousAt g x)
    (h : Change P.param Q.param P.coeff Q.coeff x (g x))
    (hq : IsLocalHomeomorphOn Q.param {g x}) (he : P.param =ᶠ[𝓝 x] Q.param ∘ g) :
    P.coeff x = Q.coeff (g x) * jac g x := by
  obtain ⟨f,hf,hf',he',ha⟩ := h
  obtain ⟨e,hy,hq'⟩ := hq _ rfl
  have hfe : f =ᶠ[𝓝 x] g := by
    have ht := e.open_source.eventually_mem hy
    have ht' : f x ∈ e.source := hf.symm ▸ hy
    filter_upwards [he'.symm.trans he,hg.eventually ht,
      hf'.continuousAt.eventually (e.open_source.eventually_mem ht')] with z hz hz' hz''
    exact e.injOn hz'' hz' (by rw [← hq']; exact hz)
  rwa [jac,hfe.fderiv_eq] at ha

/-- The live criterion to be checked before filling. -/
def RegularOverlap (P Q : Patch R) : Prop :=
  ∀ u ∈ P.domain, ∀ v ∈ Q.domain, P.Over Q (u,v) →
    Change P.param Q.param P.coeff Q.coeff u v ∧ IsLocalHomeomorphOn Q.param {v}

/-- Once a change is known on the dense open overlap, extend the determinant
identity by continuity. No determinant calculation on the central divisor. -/
theorem transition_of_germ (h : P.RegularOverlap Q) {g : ComplexModel → ComplexModel}
    (hx : x ∈ P.domain) (hy : g x ∈ Q.domain) (hg : ContDiffAt ℂ ω g x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ P.live → P.Over Q (z,g z)) :
    P.Transition Q x (g x) := by
  refine ⟨g,rfl,hg,he,?_⟩
  have hp := (P.hol _ hx).continuousAt
  have hq := ((Q.hol _ hy).continuousAt.comp hg.continuousAt).mul (jac_continuousAt hg)
  refine tendsto_nhds_unique_of_frequently_eq hp.tendsto hq.tendsto ((P.dense _ hx).mp ?_)
  filter_upwards [P.isOpen.eventually_mem hx,hg.continuousAt.eventually (Q.isOpen.eventually_mem hy),
    hg.eventually (by simp),he.eventually_nhds] with u hu hv hgu heu hlu
  obtain ⟨h₁,h₂⟩ := h _ hu _ hv (heu.self_of_nhds hlu)
  apply volume_of_germ hgu.continuousAt h₁ h₂
  filter_upwards [P.live_open.eventually_mem hlu,heu] with w hw hw'
  exact (hw' hw).2.2

theorem transition_of_live [T2Space R] (h : P.RegularOverlap Q)
    (hx : x ∈ P.domain) (hy : y ∈ Q.domain) (hm : P.Meets Q x y)
    (hl : x ∈ P.live) (hr : y ∈ Q.live)
    (hf : ContinuousAt P.param x) (hg : ContinuousAt Q.param y) :
    P.Transition Q x y :=
  transition_of_change hr (h _ hx _ hy ⟨hl,hr,hm.eq hf hg⟩).1

end Patch

end S3xS3
