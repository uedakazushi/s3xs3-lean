module
public import WideBounds

/-! Analytic continuation, including both ordered adjacent pairs of wide charts. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff
namespace Wide

def move (c : Bool) (a b : ℂ) (l : ℤ) (x : ComplexModel) :=
  if c then
    if l = 0 then triple (b*x 2) (node x/(b*x 2)) (a / x 1)
    else triple (b*node x*x 2) (1/(b*x 2)) (a*x 0)
  else triple (a*x 0) (x 1/a) (b*x 2)

theorem cases_shift {c : Bool} {l} (hl : l ∈ Set.Icc (0 : ℤ) (shift c)) :
    (c = false ∧ l = 0) ∨ (c = true ∧ l = 0) ∨ (c = true ∧ l = 1) := by
  cases c <;> simp [shift] at * <;> omega

theorem move_rel {c : Bool} {l} (hl : l ∈ Set.Icc (0 : ℤ) (shift c))
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {x} (hn : node x ≠ 0) (hx : x 2 ≠ 0) :
    Rel c a b l x (move c a b l x) := by
  obtain ⟨hx₀,hx₁⟩ := node_ne hn
  rcases cases_shift hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [move,Rel,node] <;> field_simp <;> simp

theorem Rel.eq_move {c : Bool} {l} {a b : ℂ} {x y}
    (h : Rel c a b l x y) (hl : l ∈ Set.Icc (0 : ℤ) (shift c))
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : node x ≠ 0) (hx : x 2 ≠ 0) :
    move c a b l x = y := by
  have h' := move_rel hl ha hb hn hx
  have he : (move c a b l x) 0 = y 0 ∧ (move c a b l x) 2 = y 2 := by
    cases c
    · exact ⟨h'.2.1.trans h.2.1.symm,h'.2.2.trans h.2.2.symm⟩
    · exact ⟨h'.2.2.trans h.2.2.symm,mul_left_cancel₀ hn (h'.2.1.trans h.2.1.symm)⟩
  refine triple_ext he.1 ?_ he.2
  apply mul_left_cancel₀ (node_ne (show node y ≠ 0 from h.1 ▸ hn)).1
  nth_rw 1 [← he.1]
  exact h'.1.symm.trans h.1

namespace Angle
variable {S : Six} (θ : Angle S)

def turn (i c : Bool) (k m l : ℤ) (x : ComplexModel) :=
  move c (θ.factor i k m (node x)) (θ.factor (!i) k m (node x)) l x

theorem turn_link (i : Bool) {c : Bool} (k m : ℤ) {l} (hl : l ∈ Set.Icc (0 : ℤ) (shift c))
    {x} (hn : node x ≠ 0) (hx : x 2 ≠ 0) :
    θ.Link i c k m l (x,θ.turn i c k m l x) :=
  move_rel hl (θ.factor_ne _ _ _ _) (θ.factor_ne _ _ _ _) hn hx

theorem turn_hol (i c : Bool) (k m l : ℤ) {x : ComplexModel} (hz : node x = 0) (hx : x 2 ≠ 0)
    (h : c = true → l = 0 → x 1 ≠ 0) : ContDiffAt ℂ ω (θ.turn i c k m l) x := by
  have hc (s) : ContDiffAt ℂ ω (fun z => θ.factor s k m (node z)) x :=
    (show AnalyticAt ℂ (θ.factor s k m) (node x) by rw [hz]; exact θ.factor_hol _ _ _
      ).contDiffAt.comp x (node_hol _)
  have ha := θ.factor_ne i k m (node x)
  have hb := θ.factor_ne (!i) k m (node x)
  have hn := mul_ne_zero hb hx
  unfold turn move
  split_ifs with h₁ h₂
  · exact triple_hol ((hc _).mul (ev_hol 2 _))
      ((node_hol _).div ((hc _).mul (ev_hol 2 _)) hn) ((hc _).div (ev_hol 1 _) (h h₁ h₂))
  · exact triple_hol (((hc _).mul (node_hol _)).mul (ev_hol 2 _))
      (contDiffAt_const.div ((hc _).mul (ev_hol 2 _)) hn) ((hc _).mul (ev_hol 0 _))
  · exact triple_hol ((hc _).mul (ev_hol 0 _)) ((ev_hol 1 _).div (hc _) ha)
      ((hc _).mul (ev_hol 2 _))

theorem limiting_turn {i c : Bool} {k m l} (hl : l ∈ Set.Icc (0 : ℤ) (shift c))
    {x y : ComplexModel} (hz : node x = 0) (hx : x 2 ≠ 0) (hy : y 2 ≠ 0)
    (h : ∃ᶠ p in 𝓝 (x,y), θ.Link i c k m l p ∧ node p.1 ≠ 0) :
    ContDiffAt ℂ ω (θ.turn i c k m l) x ∧ θ.turn i c k m l x = y := by
  have hx' := (((ev_cont 2).comp continuous_fst).continuousAt (x := (x,y))).eventually_ne hx
  have hy' := (((ev_cont 2).comp continuous_snd).continuousAt (x := (x,y))).eventually_ne hy
  have h₁ : c = true → l = 0 → x 1 ≠ 0 := by
    rintro rfl rfl
    have he : x 1 * y 2 = θ.factor i k m (node x) := by
      refine tendsto_nhds_unique_of_frequently_eq
        ((((ev_cont 1).comp continuous_fst).mul ((ev_cont 2).comp continuous_snd)).tendsto (x,y))
        (θ.factor_cont i k m hz).tendsto ((h.and_eventually (hx'.and hy')).mono ?_)
      rintro ⟨u,v⟩ ⟨⟨hu,hn⟩,h₁,h₂⟩
      have hp := (Rel.products hu hn h₁ h₂ (θ.factor_ne _ _ _ _) (θ.factor_ne _ _ _ _)).2.1
      rw [show shift true = 1 from rfl,sub_self,add_zero,zpow_zero,div_eq_iff (θ.factor_ne _ _ _ _),one_mul] at hp
      exact hp
    exact left_ne_zero_of_mul (he.symm ▸ θ.factor_ne i k m (node x))
  have hg := θ.turn_hol i c k m l hz hx h₁
  refine ⟨hg,tendsto_nhds_unique_of_frequently_eq
    (hg.continuousAt.tendsto.comp (continuous_fst.tendsto (x,y))) (continuous_snd.tendsto (x,y))
    ((h.and_eventually hx').mono ?_)⟩
  exact fun _ hp => Rel.eq_move hp.1.1 hl (θ.factor_ne _ _ _ _) (θ.factor_ne _ _ _ _) hp.1.2 hp.2


variable (D : S.Disc 5)

theorem link_over {i c : Bool} {k m l} {x y}
    (hx : x ∈ (θ.patch D i).domain) (hy : y ∈ (θ.patch D (target i c)).domain)
    (hn : node x ≠ 0) (hl : θ.Link i c k m l (x,y)) :
    (θ.patch D i).Over (θ.patch D (target i c)) (x,y) := by
  have hn' : node y ≠ 0 := hl.1 ▸ hn
  obtain ⟨k',hk,he⟩ := phase_reduce k
  apply (θ.over_iff D i c hx hy hn hn').mpr
  exact ⟨k',hk,m,l,by simpa only [Link,factor,A,B,he] using hl⟩

theorem compatible_to (i c : Bool) :
    (θ.patch D i).Compatible (θ.patch D (target i c)) := by
  intro x hx y hy h
  have he := θ.same_node D _ _ hx hy h
  by_cases hz : node x = 0
  · obtain ⟨k,m,l,hl,hm⟩ := θ.cluster D i c hx hy hz (P := fun _ => True)
      (h.mono fun _ hh => ⟨hh,trivial⟩)
    obtain ⟨hg,rfl⟩ := θ.limiting_turn hl hz hx.2 hy.2 (hm.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
    apply Patch.transition_of_germ (θ.regular_overlap D _ _) hx hy hg
    filter_upwards [(θ.patch D i).isOpen.eventually_mem hx,
      hg.continuousAt.eventually ((θ.patch D (target i c)).isOpen.eventually_mem hy)]
      with u hu hv hn
    exact θ.link_over D hu hv hn (θ.turn_link i k m hl hn hu.2)
  · have hz' : node y ≠ 0 := he ▸ hz
    exact Patch.transition_of_live (θ.regular_overlap D _ _) hx hy h hz hz'
      (((θ.face_fits D i hx.1 hz hx.2).local_map ((θ.patch D i).unit _ hx)).continuousAt rfl)
      (((θ.face_fits D _ hy.1 hz' hy.2).local_map
        ((θ.patch D (target i c)).unit _ hy)).continuousAt rfl)

theorem compatible (i j : Bool) : (θ.patch D i).Compatible (θ.patch D j) := by
  obtain ⟨c,rfl⟩ : ∃ c, target i c = j := by
    cases i <;> cases j <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  exact θ.compatible_to D _ _

theorem trivial_factor {i : Bool} {k m} (h : θ.factor i k m 0 = 1) :
    m = 0 ∧ phase k = 1 := by
  have he := congrArg norm h
  rw [θ.norm_factor,norm_one,
    zpow_eq_one_iff_right₀ (norm_nonneg _) (θ.shrink_lt i).ne] at he
  have hm : m = 0 := by cases i <;> simpa [orient] using he
  subst m
  exact ⟨rfl,by simpa [factor,A,B] using h⟩

theorem separated (i : Bool) : (θ.patch D i).Separated := by
  intro x hx
  by_cases hz : node x = 0
  · by_contra hf
    have h : ∃ᶠ p in 𝓝 (x,x), (θ.patch D i).Over (θ.patch D (target i false)) p ∧ p.1 ≠ p.2 := by
      intro hh
      apply hf
      filter_upwards [hh] with p hp h
      exact not_ne_iff.mp (fun hn => hp ⟨h,hn⟩)
    obtain ⟨k,m,l,hl,hm⟩ := θ.cluster D i false hx hx hz h
    obtain ⟨_,he⟩ := θ.limiting_turn hl hz hx.2 hx.2 (hm.mono fun _ hh => ⟨hh.1,hh.2.1⟩)
    have hh := congrArg (fun u : ComplexModel => u 2) he
    have hs : θ.factor (!i) k m (node x) * x 2 = x 2 := hh
    rw [hz] at hs
    obtain ⟨rfl,hk⟩ := θ.trivial_factor (mul_right_cancel₀ hx.2 (hs.trans (one_mul _).symm))
    have hx' := (((ev_cont 2).comp continuous_fst).continuousAt (x := (x,x))).eventually_ne hx.2
    obtain ⟨⟨u,v⟩,⟨hu,hn,hne⟩,hu'⟩ := (hm.and_eventually hx').exists
    have hg : θ.turn i false k 0 l u = v :=
      Rel.eq_move hu hl (θ.factor_ne _ _ _ _) (θ.factor_ne _ _ _ _) hn hu'
    exact hne (by simpa [turn,move,factor,A,B,hk] using hg)
  · exact Patch.separated_of_local
      ((θ.face_fits D i hx.1 hz hx.2).local_map ((θ.patch D i).unit _ hx))

end Angle
end Wide

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Wide.Angle.limiting_turn
#print axioms S3xS3.Analysis.Wide.Angle.compatible
#print axioms S3xS3.Analysis.Wide.Angle.separated
