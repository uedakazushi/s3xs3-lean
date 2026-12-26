module
public import NodalBounds

/-! All limiting identifications on the width one chart are regular analytic changes. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

namespace Six.Disc

variable {S : Six} {j : Fin 6} (D : S.Disc j)

def scale (_D : S.Disc j) (n : ℤ) (x : ComplexModel) := multiplier (S := S) (j := j) n (node x)

theorem scale_ne (n x) : D.scale n x ≠ 0 := E_ne _

theorem scale_hol (n) {x} (hx : x ∈ D.nodal.domain) : ContDiffAt ℂ ω (D.scale n) x :=
  (D.mult_hol n hx).contDiffAt.comp x (node_hol x)

/-- The two neighbouring charts of the nodal chain are included already
in this single parameter domain. -/
def roll (m n l : ℤ) (x : ComplexModel) :=
  let z := x 2 + (m+n*S.τ)
  let a := D.scale n x
  if l = 1 then triple (a * node x * x 0) (1 / (a*x 0)) z
  else if l = -1 then triple (a/x 1) (node x*x 1/a) z
  else triple (a*x 0) (x 1/a) z

theorem roll_link (m n l : ℤ) (hl : l ∈ Set.Icc (-1 : ℤ) 1)
    {x : ComplexModel} (hx : node x ≠ 0) : D.Link m n l (x,D.roll m n l x) := by
  obtain ⟨h₁,h₂⟩ := node_ne hx
  have ha := D.scale_ne n x
  have hv : l = 1 ∨ l = -1 ∨ l = 0 := by obtain ⟨_,_⟩ := hl; omega
  change node x = node (D.roll m n l x) ∧ (D.roll m n l x) 2 = x 2 + (m+n*S.τ) ∧
    (D.roll m n l x) 0 = D.scale n x * node x ^ l * x 0
  rcases hv with rfl|rfl|rfl <;> simp [roll,node] <;> field_simp
  simp

theorem Link.eq_roll {m n l : ℤ} {x y : ComplexModel} (h : D.Link m n l (x,y))
    (hl : l ∈ Set.Icc (-1 : ℤ) 1) (hx : node x ≠ 0) : D.roll m n l x = y := by
  have h' := D.roll_link m n l hl hx
  have he : (D.roll m n l x) 0 = y 0 := h'.2.2.trans h.2.2.symm
  refine triple_ext he ?_ (h'.2.1.trans h.2.1.symm)
  apply mul_left_cancel₀ (node_ne (show node y ≠ 0 from h.1 ▸ hx)).1
  nth_rw 1 [← he]
  exact h'.1.symm.trans h.1

theorem roll_next (m n : ℤ) {x : ComplexModel} (hx : node x ≠ 0) :
    D.scale n x * x 0 * (D.roll m n 1 x) 1 = 1 := by
  simp only [roll,ite_true,triple₁]
  exact mul_one_div_cancel (mul_ne_zero (D.scale_ne _ _) (node_ne hx).1)

theorem roll_prev (m n : ℤ) {x : ComplexModel} (hx : node x ≠ 0) :
    (D.roll m n (-1) x) 0 * x 1 = D.scale n x := by
  simp only [roll,show (-1 : ℤ) ≠ 1 by decide,ite_false,ite_true,triple₀]
  exact div_mul_cancel₀ _ (node_ne hx).2


theorem roll_hol (m n l : ℤ) {x} (hx : x ∈ D.nodal.domain)
    (h₁ : l = 1 → x 0 ≠ 0) (h₂ : l = -1 → x 1 ≠ 0) :
    ContDiffAt ℂ ω (D.roll m n l) x := by
  have hs := D.scale_hol n hx
  have ha := D.scale_ne n x
  have hz : ContDiffAt ℂ ω (fun y : ComplexModel => y 2 + (m+n*S.τ)) x :=
    (ev_hol 2 x).add contDiffAt_const
  unfold roll
  by_cases hl : l = 1
  · simp only [hl,ite_true]
    exact triple_hol ((hs.mul (node_hol _)).mul (ev_hol 0 _))
      (contDiffAt_const.div (hs.mul (ev_hol 0 _)) (mul_ne_zero ha (h₁ hl))) hz
  simp only [hl,ite_false]
  by_cases hl' : l = -1
  · simp only [hl',ite_true]
    exact triple_hol (hs.div (ev_hol 1 _) (h₂ hl'))
      (((node_hol _).mul (ev_hol 1 _)).div hs ha) hz
  simp only [hl',ite_false]
  exact triple_hol (hs.mul (ev_hol 0 _)) ((ev_hol 1 _).div hs ha) hz

theorem limiting_roll {m n l : ℤ} (hl : l ∈ Set.Icc (-1 : ℤ) 1)
    {x y} (hx : x ∈ D.nodal.domain)
    (h : ∃ᶠ p in 𝓝 (x,y), D.Link m n l p ∧ node p.1 ≠ 0) :
    ContDiffAt ℂ ω (D.roll m n l) x ∧ D.roll m n l x = y ∧
      (l = 1 → D.scale n x * x 0 * y 1 = 1) ∧
      (l = -1 → y 0 * x 1 = D.scale n x) := by
  have hs := ((D.scale_hol n hx).continuousAt.comp
    (continuous_fst.continuousAt (x := (x,y))))
  have h₁ : l = 1 → D.scale n x * x 0 * y 1 = 1 := by
    rintro rfl
    refine tendsto_nhds_unique_of_frequently_eq
      ((hs.mul ((ev_cont 0).comp continuous_fst).continuousAt).mul
        ((ev_cont 1).comp continuous_snd).continuousAt).tendsto tendsto_const_nhds (h.mono ?_)
    rintro ⟨u,v⟩ ⟨hu,hu'⟩
    obtain rfl := Link.eq_roll D hu hl hu'
    exact D.roll_next _ _ hu'
  have h₂ : l = -1 → y 0 * x 1 = D.scale n x := by
    rintro rfl
    refine tendsto_nhds_unique_of_frequently_eq
      (((ev_cont 0).comp continuous_snd).continuousAt.mul
        ((ev_cont 1).comp continuous_fst).continuousAt).tendsto hs.tendsto (h.mono ?_)
    rintro ⟨u,v⟩ ⟨hu,hu'⟩
    obtain rfl := Link.eq_roll D hu hl hu'
    exact D.roll_prev _ _ hu'
  have hg := D.roll_hol m n l hx (fun e => by
    intro he
    simpa [he] using h₁ e) (fun e => by
    intro he
    exact D.scale_ne n x (by rw [← h₂ e,he,mul_zero]))
  refine ⟨hg,?_,h₁,h₂⟩
  exact tendsto_nhds_unique_of_frequently_eq
    (hg.continuousAt.tendsto.comp (continuous_fst.tendsto (x,y)))
    (continuous_snd.tendsto (x,y)) (h.mono fun _ hu => Link.eq_roll D hu.1 hl hu.2)

theorem nodal_compatible (hw : width j = 1) : D.nodal.Compatible D.nodal := by
  intro x hx y hy h
  have he := D.nodal_same hx hy h
  by_cases hz : node x = 0
  · obtain ⟨m,n,l,hl,hm⟩ := D.cluster hw hx hy hz (P := fun _ => True)
      (h.mono fun _ hh => ⟨hh,trivial⟩)
    obtain ⟨hg,rfl,_,_⟩ := D.limiting_roll hl hx (hm.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
    apply Patch.transition_of_germ D.nodal_live_compat hx hy hg
    filter_upwards [D.nodal.isOpen.eventually_mem hx,
      hg.continuousAt.eventually (D.nodal.isOpen.eventually_mem hy)] with u hu hv hn
    have hh := D.roll_link m n l hl hn
    have hn' : node (D.roll m n l u) ≠ 0 := hh.1 ▸ (show node u ≠ 0 from hn)
    exact ⟨hn,hn',(D.simple_eq hw hu hv hn hn').mpr ⟨hh.1,m,n,l,hh.2⟩⟩
  · have hz' : node y ≠ 0 := he ▸ hz
    exact Patch.transition_of_live D.nodal_live_compat hx hy h hz hz'
      (((D.simple_fits hx hz).local_map (D.nodal.unit _ hx)).continuousAt rfl)
      (((D.simple_fits hy hz').local_map (D.nodal.unit _ hy)).continuousAt rfl)


theorem nodal_separated (hw : width j = 1) : D.nodal.Separated := by
  intro x hx
  by_cases hz : node x = 0
  · by_contra hf
    have h : ∃ᶠ p in 𝓝 (x,x), D.nodal.Over D.nodal p ∧ p.1 ≠ p.2 := by
      intro hh
      apply hf
      filter_upwards [hh] with p hp h
      exact not_ne_iff.mp (fun hn => hp ⟨h,hn⟩)
    obtain ⟨m,n,l,hl,hm⟩ := D.cluster hw hx hx hz h
    obtain ⟨_,he,h₁,h₂⟩ := D.limiting_roll hl hx (hm.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
    have hl0 : l = 0 := by
      have ha : l ≠ 1 := fun e => zero_ne_one (by
        rw [← h₁ e,mul_assoc,← show node x = x 0 * x 1 from rfl,hz,mul_zero])
      have hb : l ≠ -1 := fun e => D.scale_ne n x ((h₂ e).symm.trans hz)
      obtain ⟨_,_⟩ := hl
      omega
    subst l
    have hshift := congrArg (fun u : ComplexModel => u 2) he
    have hsum : (m:ℂ) + n*S.τ = 0 := by simpa [roll] using hshift
    have hn : n = 0 := by
      have hi := congrArg Complex.im hsum
      simpa [S.τ_im] using hi
    subst n
    have hmo : m = 0 := by simpa using hsum
    subst m
    obtain ⟨⟨u,v⟩,hu,hu',hne⟩ := hm.exists
    have h := Link.eq_roll D hu hl hu'
    exact hne (by simpa [roll,scale,multiplier] using h)
  · exact Patch.separated_of_local ((D.simple_fits hx hz).local_map (D.nodal.unit _ hx))

end Six.Disc
end S3xS3.Analysis

#print axioms S3xS3.Analysis.Six.Disc.limiting_roll
#print axioms S3xS3.Analysis.Six.Disc.nodal_compatible
#print axioms S3xS3.Analysis.Six.Disc.nodal_separated
