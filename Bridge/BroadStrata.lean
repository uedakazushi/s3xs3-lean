module
public import AxisCharts

/-! The normalized representatives on the two panels of the width-nineteen fibre. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet


open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap
namespace Six
local notation "W" => ℂ × ℂ
local notation "I" => unitInterval
variable (S : Six) {G : Type} [AddCommGroup G]

open Stratum Wide

theorem broad_domain (i : Bool) {x} (hx : node x = 0) (hu : x 2 ≠ 0) :
    x ∈ (S.angle.patch (S.disc 5) i).domain :=
  ⟨by change node x ∈ Metric.ball 0 (S.disc 5).r; rw [hx]; exact Metric.mem_ball_self (S.disc 5).pos,hu⟩

theorem broad_eq (i j : Bool) {x y} (hx : node x = 0) (hy : node y = 0)
    (hu : x 2 ≠ 0) (hv : y 2 ≠ 0) :
    (S.broad i).view x = (S.broad j).view y ↔
      (S.angle.patch (S.disc 5) i).Meets (S.angle.patch (S.disc 5) j) x y :=
  S.showEnd_eq ((S.disc 5).wideFill S.angle) (by
    change S.cuspFill (Fin.last 5) = _
    simp only [cuspFill,Fin.lastCases_last,disc,angle]) i j
    (S.broad_domain i hx hu) (S.broad_domain j hy hv)

theorem broad_turn (i c : Bool) (k m l : ℤ) (hl : l ∈ Icc (0 : ℤ) (Wide.shift c))
    {x y} (hx : node x = 0) (hy : node y = 0) (hu : x 2 ≠ 0) (hv : y 2 ≠ 0)
    (h : c = true → l = 0 → x 1 ≠ 0) (he : S.angle.turn i c k m l x = y) :
    (S.broad i).view x = (S.broad (Wide.target i c)).view y := by
  rw [S.broad_eq i _ hx hy hu hv]
  have hd := S.broad_domain i hx hu
  have hd' := S.broad_domain (Wide.target i c) hy hv
  subst y
  have hg := (S.angle.turn_hol i c k m l hx hu h).continuousAt
  refine Patch.Continues.meets ⟨_,rfl,hg,?_⟩ hd
  filter_upwards [(S.angle.patch (S.disc 5) i).isOpen.eventually_mem hd,
    hg.eventually ((S.angle.patch (S.disc 5) (Wide.target i c)).isOpen.eventually_mem hd')]
    with u hu hv hn
  exact S.angle.link_over (S.disc 5) hu hv hn (S.angle.turn_link i k m hl hn hu.2)

def broadPoint (i : Bool) (a z : ℂ) := (S.broad i).view (triple a 0 z)
def broadAxis (i : Bool) (p : W) := S.broadPoint i (E p.1) (E (p.1+p.2))
def broadNode (i : Bool) (z : ℂ) := S.broadPoint i 0 (E z)

theorem broadPoint_turn (i c : Bool) (a b) {z w} (hz : z ≠ 0) (hw : w ≠ 0)
    (he : S.broadPoint i a z = S.broadPoint (Wide.target i c) b w) :
    ∃ k m l : ℤ, l ∈ Icc (0 : ℤ) (Wide.shift c) ∧
      S.angle.turn i c k m l (triple a 0 z) = triple b 0 w := by
  have hx : node (triple a 0 z) = 0 := by simp [node]
  have hy : node (triple b 0 w) = 0 := by simp [node]
  have h := (S.broad_eq i _ hx hy hz hw).mp he
  obtain ⟨k,m,l,hl,hm⟩ := S.angle.cluster (S.disc 5) i c
    (S.broad_domain _ hx hz) (S.broad_domain _ hy hw) hx (P := fun _ ↦ True)
    (h.mono fun _ hh ↦ ⟨hh,trivial⟩)
  exact ⟨k,m,l,hl,(S.angle.limiting_turn hl hx hz hw
    (hm.mono fun _ hh ↦ ⟨hh.1,hh.2.1⟩)).2⟩

theorem broadPoint_distinct (i j : Bool) (hij : i ≠ j) (a b) {z w}
    (hz : z ≠ 0) (hw : w ≠ 0) : S.broadPoint i a z ≠ S.broadPoint j b w := by
  have hj : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  intro he
  obtain ⟨k,m,l,hl,ht⟩ := S.broadPoint_turn i true a b hz hw he
  rcases cases_shift hl with ⟨hf,_⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · contradiction
  · exact hw (by simpa [Angle.turn,Wide.move] using
      (congrArg (fun x : ComplexModel ↦ x 2) ht).symm)
  · have hh := congrArg (fun x : ComplexModel ↦ x 1) ht
    simp [Angle.turn,Wide.move,node,hz,S.angle.factor_ne] at hh

theorem broadPoint_eq (i : Bool) (a b) {z w} (hz : z ≠ 0) (hw : w ≠ 0) :
    S.broadPoint i a z = S.broadPoint i b w ↔ ∃ k m : ℤ,
      b = S.angle.factor i k m 0 * a ∧ w = S.angle.factor (!i) k m 0 * z := by
  constructor
  · intro he
    obtain ⟨k,m,l,_,ht⟩ := S.broadPoint_turn i false a b hz hw he
    refine ⟨k,m,?_,?_⟩
    · simpa [Angle.turn,Wide.move,node] using (congrArg (fun x : ComplexModel ↦ x 0) ht).symm
    · simpa [Angle.turn,Wide.move,node] using (congrArg (fun x : ComplexModel ↦ x 2) ht).symm
  · rintro ⟨k,m,hb,he⟩
    have hx : node (triple a 0 z) = 0 := by simp [node]
    have hy : node (triple b 0 w) = 0 := by simp [node]
    exact S.broad_turn i false k m 0 (by decide) hx hy hz hw (by simp)
      (by simp [Angle.turn,Wide.move,node,hb,he])

theorem broad_other (i : Bool) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    (S.broad i).view (triple 0 u z) = S.broadPoint (!i) z (1/u) := by
  have hx : node (triple 0 u z) = 0 := by simp [node]
  have hy : node (triple z 0 (1/u)) = 0 := by simp [node]
  have he (j) : S.angle.factor j 0 0 0 = 1 := by cases j <;> simp [Angle.factor,Angle.A,Angle.B,phase]
  exact S.broad_turn i true 0 0 0 (by decide) hx hy hz (one_div_ne_zero hu) (fun _ _ ↦ hu)
    (by simp [Angle.turn,Wide.move,node,he])


def smoothFaces := range (S.broadAxis false) ∪ range (S.broadAxis true)
def doubleCurves := range (S.broadNode false) ∪ range (S.broadNode true)

theorem axis_subset (i) : range (S.broadAxis i) ⊆ S.smoothFaces := by
  cases i
  · exact subset_union_left
  · exact subset_union_right

theorem curve_subset (i) : range (S.broadNode i) ⊆ S.doubleCurves := by
  cases i
  · exact subset_union_left
  · exact subset_union_right

theorem faces_disjoint : Disjoint (range (S.broadAxis false)) (range (S.broadAxis true)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact S.broadPoint_distinct true false (by decide) _ _ (E_ne _) (E_ne _) h

theorem curves_disjoint : Disjoint (range (S.broadNode false)) (range (S.broadNode true)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact S.broadPoint_distinct true false (by decide) _ _ (E_ne _) (E_ne _) h

theorem broad_disjoint : Disjoint S.smoothFaces S.doubleCurves := by
  have hd (i j) : Disjoint (range (S.broadAxis i)) (range (S.broadNode j)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    by_cases hij : j = i
    · subst j
      obtain ⟨k,m,he,_⟩ := (S.broadPoint_eq i _ _ (E_ne _) (E_ne _)).mp h
      exact E_ne _ (he.trans (mul_zero _))
    · exact S.broadPoint_distinct j i hij _ _ (E_ne _) (E_ne _) h
  simp only [smoothFaces,doubleCurves,disjoint_union_left,disjoint_union_right,hd,and_self]

theorem broadPoint_axis (i : Bool) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    S.broadPoint i a z ∈ S.smoothFaces := by
  apply S.axis_subset i
  exact ⟨(Analysis.L a,Analysis.L z-Analysis.L a),by simp [broadAxis,E_L ha,E_L hz]⟩

theorem broad_axis_mem (i : Bool) {x} (hz : node x = 0) (hu : x 2 ≠ 0)
    (h : x 0 ≠ 0 ∨ x 1 ≠ 0) : (S.broad i).view x ∈ S.smoothFaces := by
  rcases h with h|h
  · have he : x 1 = 0 := (mul_eq_zero.mp hz).resolve_left h
    have hp := S.broadPoint_axis i h hu
    unfold broadPoint at hp
    rwa [← he,triple_e] at hp
  · have he : x 0 = 0 := (mul_eq_zero.mp hz).resolve_right h
    have hv := S.broad_other i _ _ h hu
    rw [← he,triple_e] at hv
    rw [hv]
    exact S.broadPoint_axis _ hu (one_div_ne_zero h)

theorem broad_set : S.endSet (some 5) = S.smoothFaces ∪ S.doubleCurves := by
  rw [S.endSet_eq ((S.disc 5).wideFill S.angle) (by
    change S.cuspFill (Fin.last 5) = _
    simp only [cuspFill,Fin.lastCases_last,disc,angle])]
  ext z
  constructor
  · rintro ⟨i,x,hx,hl,rfl⟩
    have hz : node x = 0 := not_ne_iff.mp hl
    have hu : x 2 ≠ 0 := hx.2
    by_cases h : x 0 ≠ 0 ∨ x 1 ≠ 0
    · exact Or.inl (S.broad_axis_mem i hz hu h)
    push Not at h
    refine Or.inr (S.curve_subset i ⟨Analysis.L (x 2),?_⟩)
    change (S.broad i).view (triple 0 0 (E (Analysis.L (x 2)))) = (S.broad i).view x
    rw [E_L hu]
    exact congrArg _ (triple_ext h.1.symm h.2.symm rfl)
  · have hm (i a z) : ∃ x, x ∈ (S.angle.patch (S.disc 5) i).domain ∧
        x ∉ (S.angle.patch (S.disc 5) i).live ∧
        (S.broad i).view x = S.broadPoint i a (E z) := by
      have ht : node (triple a 0 (E z)) = 0 := by simp [node]
      exact ⟨_,S.broad_domain i ht (E_ne _),fun h ↦ h ht,rfl⟩
    rintro ((⟨p,rfl⟩|⟨p,rfl⟩)|(⟨p,rfl⟩|⟨p,rfl⟩))
    · exact ⟨false,hm false _ _⟩
    · exact ⟨true,hm true _ _⟩
    · exact ⟨false,hm false _ _⟩
    · exact ⟨true,hm true _ _⟩


theorem broadAxis_along (i : Bool) : NormalChart.Along S.openPart (S.broadAxis i) ℂ := by
  refine (S.broad i).along wideAxis wideAxis_local
    (fun _ ↦ S.broad_domain i (node_wideAxis _) (E_ne _)) ?_ ?_
  · intro y
    simp [wideAxis,axis,expLast,broadAxis,broadPoint]
    rfl
  · intro p hp
    exact (S.broad_mem i hp.1 hp.2).trans (by rw [node_wideAxis])

theorem broadNode_along (i : Bool) : NormalChart.Along
    (S.openPart ∪ S.smoothFaces) (S.broadNode i) W := by
  refine (S.broad i).along (expLast ∘ cross) (exp_local.comp cross_local)
    (fun y ↦ S.broad_domain i (by simp [expLast,cross,node]) (E_ne _)) (fun _ ↦ rfl) ?_
  rintro ⟨z,a,c⟩ hp
  have he := S.broad_mem i (x := triple a c (E z)) hp.1 (E_ne _)
  change (S.broad i).view (triple a c (E z)) ∈ S.openPart ∪ S.smoothFaces ↔ (a,c) ≠ (0,0)
  constructor
  · rintro h e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases h with h|h
    · exact (he.mp h) (by simp [node])
    · exact disjoint_left.mp S.broad_disjoint h (S.curve_subset i ⟨z,rfl⟩)
  · intro h
    by_cases hn : node (triple a c (E z)) = 0
    · exact Or.inr (S.broad_axis_mem i hn (E_ne _) (show a ≠ 0 ∨ c ≠ 0 by
        simpa [imp_iff_not_or] using h))
    · exact Or.inl (he.mpr hn)

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.broadPoint_distinct
#print axioms S3xS3.Analysis.Six.broadPoint_eq
#print axioms S3xS3.Analysis.Six.broad_set
#print axioms S3xS3.Analysis.Six.broadAxis_along
#print axioms S3xS3.Analysis.Six.broadNode_along
