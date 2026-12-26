module
public import S3xS3.Gluing
public import Mathlib.Topology.Homotopy.Lifting

/-! Extending lifts by radial homotopies and descending them through a patch presentation. -/
@[expose] public section
noncomputable section
namespace S3xS3
open Set Filter
open scoped ContDiff Topology

namespace Lifts
variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  {p : Y → X}

theorem hausdorff [T2Space X] (hp : IsCoveringMap p) : T2Space Y := by
  constructor
  intro x y h
  by_cases he : p x = p y
  · exact hp.isSeparatedMap x y he h
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation he
  exact ⟨_,_,hu.preimage hp.continuous,hv.preimage hp.continuous,hx,hy,hd.preimage _⟩

/-- Work on the ambient parameter space, retaining continuity on the prescribed set. -/
theorem deform (hp : IsCoveringMap p) {s : Set A} (H : unitInterval → A → X)
    (hH : Continuous (fun z : unitInterval × s => H z.1 z.2))
    {f : A → Y} (hf : ContinuousOn f s) (h₀ : ∀ x ∈ s, H 0 x = p (f x)) :
    ∃ K : unitInterval → A → Y,
      Continuous (fun z : unitInterval × s => K z.1 z.2) ∧
      (∀ t x, x ∈ s → p (K t x) = H t x) ∧ ∀ x ∈ s, K 0 x = f x := by
  classical
  let h : C(unitInterval × s,X) := ⟨_,hH⟩
  let g : C(s,Y) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩
  have e (x : s) : h (0,x) = p (g x) := h₀ _ x.property
  let k := hp.liftHomotopy h g e
  refine ⟨fun t x => if hx : x ∈ s then k (t,⟨x,hx⟩) else f x,?_,?_,?_⟩
  · simpa only [dite_eq_left (Subtype.property _), Subtype.coe_eta] using k.continuous
  · intro t x hx
    simp only [dite_eq_left hx]
    exact congr_fun (hp.liftHomotopy_lifts h g e) (t,⟨x,hx⟩)
  · intro x hx
    simp only [dite_eq_left hx]
    exact hp.liftHomotopy_zero h g e ⟨x,hx⟩

theorem endpoint {s : Set A} {Y : Type*} [TopologicalSpace Y]
    {K : unitInterval → A → Y} (hK : Continuous (fun z : unitInterval × s => K z.1 z.2))
    (t : unitInterval) : ContinuousOn (K t) s :=
  continuousOn_iff_continuous_domRestrict.mpr (hK.comp (continuous_const.prodMk continuous_id))

theorem time {s : Set A} {Y : Type*} [TopologicalSpace Y]
    {K : unitInterval → A → Y} (hK : Continuous (fun z : unitInterval × s => K z.1 z.2))
    {x} (hx : x ∈ s) : Continuous (fun t => K t x) :=
  hK.comp (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : s))))


/-- If an open chart can be contracted onto the same locus as a map into
its connected live part, every lift on that part extends to the chart. -/
theorem radial (hp : IsCoveringMap p) {s l : Set A} (hl : IsPreconnected (s ∩ l))
    {q : A → X} (hq : ContinuousOn q s) {f : A → Y} (hf : ContinuousOn f (s ∩ l))
    (he : ∀ x ∈ s ∩ l, p (f x) = q x)
    (H : unitInterval → A → A) (hH : Continuous (fun z : unitInterval × s => H z.1 z.2))
    (hs : ∀ t, MapsTo (H t) s s) (hone : ∀ x ∈ s, H 1 x = x)
    (g : A → A) (hg : ContinuousOn g s) (hm : MapsTo g s (s ∩ l))
    (hz : ∀ x ∈ s, H 0 (g x) = H 0 x) {a : A} (ha : a ∈ s) (hga : g a = a) :
    ∃ F : A → Y, ContinuousOn F s ∧ (∀ x ∈ s, p (F x) = q x) ∧ EqOn F f (s ∩ l) := by
  let h := fun t x => q (H t x)
  have hc : Continuous (fun z : unitInterval × s => h z.1 z.2) :=
    hq.comp_continuous hH fun z => hs _ z.2.property
  have gg : Continuous (fun x : s => (⟨g x,(hm x.property).1⟩ : s)) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hrev : Continuous (fun z : unitInterval × s => h (unitInterval.symm z.1) (g z.2)) :=
    hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk (gg.comp continuous_snd))
  obtain ⟨K,hK,hpK,hK₀⟩ := deform hp (s := s) (fun t x => h (unitInterval.symm t) (g x))
    hrev (hf.comp hg hm) (fun x hx => by
      simp only [unitInterval.symm_zero,h,Function.comp_apply,hone _ (hm hx).1,he _ (hm hx)])
  obtain ⟨F,hF,hpF,hF₀⟩ := deform hp h hc (endpoint hK 1) (fun x hx => by
    rw [hpK _ _ hx,unitInterval.symm_one]
    simp only [h,hz x hx])
  have h1 (x) (hx : x ∈ s) : p (F 1 x) = q x := by rw [hpF _ _ hx]; simp only [h,hone _ hx]
  refine ⟨F 1,endpoint hF 1,h1,?_⟩
  have hk : (fun t => F t a) = fun t => K (unitInterval.symm t) a := by
    apply hp.eq_of_comp_eq (time hF ha) ((time hK ha).comp unitInterval.continuous_symm) _ 0
    · simp only [Function.comp_apply,unitInterval.symm_zero,hF₀ a ha]
    · funext t
      simp only [Function.comp_apply,hpF _ a ha,hpK _ a ha,unitInterval.symm_symm,hga]
  apply hp.eqOn_of_comp_eqOn hl ((endpoint hF 1).mono inter_subset_left) hf
      (fun x hx => (h1 x hx.1).trans (he x hx).symm) (a := a)
  · simpa only [hga] using hm ha
  · simpa only [unitInterval.symm_one,hK₀ a ha,Function.comp_apply,hga] using congr_fun hk 1

end Lifts


namespace Gluing
variable {ι R Y : Type*} [TopologicalSpace Y] (D : Gluing ι R)

/-- Matching on the dense open sets implies matching on fibres of the quotient. -/
theorem lift_section [T2Space Y] {p : Y → D.Space} (f : R → Y)
    (hl : ∀ i, ∃ F : ComplexModel → Y, ContinuousOn F (D.patch i).domain ∧
      (∀ x ∈ (D.patch i).domain, p (F x) = D.param i x) ∧
        EqOn F (f ∘ (D.patch i).param) ((D.patch i).domain ∩ (D.patch i).live)) :
    ∃ σ : D.Space → Y, Continuous σ ∧ Function.RightInverse σ p := by
  choose F hc hp he using hl
  let g : C(D.Source,Y) := ⟨fun z => F z.1 z.2,continuous_sigma_iff.mpr fun i =>
    continuousOn_iff_continuous_domRestrict.mp (hc i)⟩
  let q : C(D.Source,D.Space) := ⟨D.project,D.project_open.continuous⟩
  have hq : Topology.IsQuotientMap (q : D.Source → D.Space) := D.project_open.isQuotientMap
  have hg : Function.FactorsThrough (g : D.Source → Y) q := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hxy : (D.patch i).Meets (D.patch j) x.val y.val := D.inc_eq.mp h
    have h₁ := (D.patch i).isOpen.mem_nhds x.property
    have h₂ := (D.patch j).isOpen.mem_nhds y.property
    apply tendsto_nhds_unique_of_frequently_eq
      (((hc i).continuousAt h₁).tendsto.comp (continuous_fst.tendsto (x.val,y.val)))
      (((hc j).continuousAt h₂).tendsto.comp (continuous_snd.tendsto (x.val,y.val)))
    refine hxy.mp ?_
    filter_upwards [(continuous_fst.tendsto (x.val,y.val)) h₁,
      (continuous_snd.tendsto (x.val,y.val)) h₂] with z hz hz' hov
    exact (he i ⟨hz,hov.1⟩).trans ((congrArg f hov.2.2).trans (he j ⟨hz',hov.2.1⟩).symm)
  refine ⟨hq.lift g hg,(hq.lift g hg).continuous,?_⟩
  intro z
  obtain ⟨⟨i,x⟩,rfl⟩ := hq.surjective z
  have hj := DFunLike.congr_fun (hq.lift_comp g hg) ⟨i,x⟩
  exact (congrArg p hj).trans ((hp i _ x.property).trans (D.param_eq_inc x.property))

end Gluing

end S3xS3
