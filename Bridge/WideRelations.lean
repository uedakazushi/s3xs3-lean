module
public import WideCharts

/-! Uniform orbit relation for all four ordered pairs of wide charts. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period
open scoped ContDiff

namespace Wide

def target (i c : Bool) := if c then !i else i

/-- Both self-overlaps and both ordered adjacent overlaps. -/
def Rel (c : Bool) (a b : ℂ) (l : ℤ) (x y : ComplexModel) : Prop :=
  node x = node y ∧
    if c then node x * y 2 = a * node x ^ l * x 0 ∧ y 0 = b * node x ^ l * x 2
    else y 0 = a * node x ^ l * x 0 ∧ y 2 = b * node x ^ l * x 2

namespace Angle
variable {S : Six} (θ : Angle S) (D : S.Disc 5)

def factor (i : Bool) (k m : ℤ) (q : ℂ) := if i then θ.B k m q else θ.A k m q

theorem factor_ne (i k m q) : θ.factor i k m q ≠ 0 := by
  cases i
  · exact θ.A_ne _ _ _
  · exact θ.B_ne _ _ _

theorem factor_hol (i k m) : AnalyticAt ℂ (θ.factor i k m) 0 := by
  cases i
  · exact θ.A_hol _ _
  · exact θ.B_hol _ _

def Link (i c : Bool) (k m l : ℤ) (p : Pair3) : Prop :=
  Rel c (θ.factor i k m (node p.1)) (θ.factor (!i) k m (node p.1)) l p.1 p.2

theorem panels (i c : Bool) (k m : ℤ) {x y} (he : node x = node y) (hx : node x ≠ 0) :
    (∃ l : ℤ, panel (target i c) y 1 =
      θ.A k m (node x) * node x ^ l * panel i x 1 ∧
      panel (target i c) y 2 = θ.B k m (node x) * node x ^ l * panel i x 2) ↔
    ∃ l, θ.Link i c k m l (x,y) := by
  cases i <;> cases c <;> simp only [Link,Rel,target,factor,panel,ite_true,ite_false,
    Bool.false_eq_true,Bool.not_false,Bool.not_true,triple₁,triple₂,← he,true_and]
  · constructor
    · rintro ⟨l,h₁,h₂⟩
      refine ⟨l,h₂,?_⟩
      apply mul_left_cancel₀ hx
      rw [h₁]
      ring
    · rintro ⟨l,h₁,h₂⟩
      exact ⟨l,by rw [h₂]; ring,h₁⟩
  · constructor
    · rintro ⟨l,h₁,h₂⟩
      refine ⟨l+1,?_⟩
      rw [zpow_add₀ hx,zpow_one]
      constructor
      · rw [h₂]; ring
      · rw [h₁]; ring
    · rintro ⟨l,h₁,h₂⟩
      refine ⟨l-1,?_⟩
      rw [zpow_sub₀ hx,zpow_one]
      constructor
      · rw [h₂]; field_simp
      · apply mul_left_cancel₀ hx
        rw [h₁]; field_simp

theorem over_iff (i c) {x y} (hx : x ∈ (θ.patch D i).domain)
    (hy : y ∈ (θ.patch D (target i c)).domain) (hn : node x ≠ 0) (hn' : node y ≠ 0) :
    (θ.patch D i).Over (θ.patch D (target i c)) (x,y) ↔
      ∃ k ∈ Set.Ico (0 : ℤ) 19, ∃ m l, θ.Link i c k m l (x,y) := by
  have aux (he : node x = node y) :
      θ.face D i x = θ.face D (target i c) y ↔
        ∃ k ∈ Set.Ico (0 : ℤ) 19, ∃ m l, θ.Link i c k m l (x,y) := by
    obtain ⟨h₁,h₂⟩ := panel_ne i hn hx.2
    obtain ⟨h₃,h₄⟩ := panel_ne (target i c) hn' hy.2
    simp only [face,Function.comp_apply]
    rw [θ.torus_eq D (by rw [panel_base]; exact hx.1) (by rwa [panel_base]) h₁ h₂
      (by rw [panel_base,panel_base,he]) h₃ h₄,panel_base]
    refine exists_congr fun k => and_congr_right fun _ => exists_congr fun m => ?_
    exact θ.panels _ _ _ _ he hn
  constructor
  · intro h
    exact (aux (θ.face_base_eq D _ _ hx hy h)).mp h.2.2
  · rintro h
    obtain ⟨k,hk,m,l,hl⟩ := h
    exact ⟨hn,hn',(aux hl.1).mpr ⟨k,hk,m,l,hl⟩⟩

end Angle

def shift (c : Bool) : ℤ := if c then 1 else 0

def prod1 (c : Bool) (p : Pair3) : ℂ :=
  if c then p.1 0 / p.2 2 else p.1 0 * p.2 1
def prod2 (c : Bool) (p : Pair3) : ℂ :=
  if c then p.1 1 * p.2 2 else p.2 0 * p.1 1
def prod3 (c : Bool) (p : Pair3) : ℂ :=
  if c then p.1 2 * p.2 1 else p.1 2 / p.2 2
def prod4 (c : Bool) (p : Pair3) : ℂ :=
  if c then p.2 0 / p.1 2 else p.2 2 / p.1 2

theorem products_cont (c : Bool) {x y : ComplexModel} (hx : x 2 ≠ 0) (hy : y 2 ≠ 0) :
    ContinuousAt (prod1 c) (x,y) ∧ ContinuousAt (prod2 c) (x,y) ∧
    ContinuousAt (prod3 c) (x,y) ∧ ContinuousAt (prod4 c) (x,y) := by
  have f (i) := ((ev_cont i).comp continuous_fst).continuousAt (x := (x,y))
  have g (i) := ((ev_cont i).comp continuous_snd).continuousAt (x := (x,y))
  cases c
  · exact ⟨(f 0).mul (g 1),(g 0).mul (f 1),(f 2).div (g 2) hy,(g 2).div (f 2) hx⟩
  · exact ⟨(f 0).div (g 2) hy,(f 1).mul (g 2),(f 2).mul (g 1),(g 0).div (f 2) hx⟩

theorem Rel.products {a b : ℂ} {c : Bool} {l : ℤ} {x y : ComplexModel}
    (h : Rel c a b l x y) (hn : node x ≠ 0) (hx : x 2 ≠ 0) (hy : y 2 ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a * prod1 c (x,y) = node x ^ (1-l) ∧
    prod2 c (x,y) / a = node x ^ (l+(1-shift c)) ∧
    b * prod3 c (x,y) = node x ^ (shift c-l) ∧
    prod4 c (x,y) / b = node x ^ l := by
  have he := h.1
  have hp := h.2
  have he' : y 0 * y 1 = node x := he.symm
  have hn' := zpow_ne_zero l hn
  rw [zpow_sub₀ hn,zpow_one,zpow_add₀ hn]
  cases c
  · change y 0 = a * node x ^ l * x 0 ∧ y 2 = b * node x ^ l * x 2 at hp
    simp only [prod1,prod2,prod3,prod4,shift,Bool.false_eq_true,ite_false,
      sub_zero,zpow_sub₀ hn,zpow_one,zpow_zero]
    refine ⟨?_,?_,?_,?_⟩
    · rw [hp.1] at he'
      rw [eq_div_iff hn']
      linear_combination he'
    · rw [hp.1]
      field_simp
      unfold node
      ring
    · rw [hp.2]
      field_simp
    · rw [hp.2]
      field_simp
  · change node x * y 2 = a * node x ^ l * x 0 ∧ y 0 = b * node x ^ l * x 2 at hp
    simp only [prod1,prod2,prod3,prod4,shift,ite_true,sub_self,zpow_sub₀ hn,zpow_one,zpow_zero,mul_one]
    refine ⟨?_,?_,?_,?_⟩
    · field_simp
      linear_combination -hp.1
    · rw [div_eq_iff ha]
      apply mul_left_cancel₀ (node_ne hn).1
      rw [← mul_assoc,← show node x = x 0 * x 1 from rfl,hp.1]
      ring
    · rw [hp.2] at he'
      rw [eq_div_iff hn']
      linear_combination he'
    · rw [hp.2]
      field_simp

end Wide

end S3xS3.Analysis

#print axioms S3xS3.Analysis.Wide.Angle.over_iff
#print axioms S3xS3.Analysis.Wide.Rel.products
