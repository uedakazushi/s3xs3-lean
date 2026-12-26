module
public import AxisCharts

/-! Normalize both axes in the width-one charts and determine the two lattices. -/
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

open Stratum

theorem Disc.node_zero_mem {S : Six} {j} (D : S.Disc j) {x} (hz : node x = 0) :
    x ∈ D.nodal.domain := by
  change node x ∈ Metric.ball 0 D.r
  rw [hz]
  exact Metric.mem_ball_self D.pos

theorem Disc.meets_roll {S : Six} {j} (D : S.Disc j) (hw : width j = 1)
    (m n l : ℤ) (hl : l ∈ Icc (-1 : ℤ) 1)
    {x y} (hz : node x = 0) (hw' : node y = 0)
    (h₁ : l = 1 → x 0 ≠ 0) (h₂ : l = -1 → x 1 ≠ 0) (he : D.roll m n l x = y) :
    D.nodal.Meets D.nodal x y := by
  have hx := D.node_zero_mem hz
  have hy := D.node_zero_mem hw'
  subst y
  have hg := (D.roll_hol m n l hx h₁ h₂).continuousAt
  refine Patch.Continues.meets ⟨_,rfl,hg,?_⟩ hx
  filter_upwards [D.nodal.isOpen.eventually_mem hx,
    hg.eventually (D.nodal.isOpen.eventually_mem hy)] with u hu hv hn
  have hh := D.roll_link m n l hl hn
  have hn' : node (D.roll m n l u) ≠ 0 := hh.1 ▸ (show node u ≠ 0 from hn)
  exact ⟨hn,hn',(D.simple_eq hw hu hv hn hn').mpr ⟨hh.1,m,n,l,hh.2⟩⟩

theorem thin_eq (i : Fin 5) {x y} (hx : node x = 0) (hy : node y = 0) :
    (S.thin i).view x = (S.thin i).view y ↔
      (S.disc i.castSucc).nodal.Meets (S.disc i.castSucc).nodal x y := by
  exact S.showEnd_eq ((S.disc i.castSucc).simpleFill (by simp [width]))
    (by simp only [fills,cuspFill,Fin.lastCases_castSucc,disc]) () () ((S.disc i.castSucc).node_zero_mem hx)
    ((S.disc i.castSucc).node_zero_mem hy)

def thinPoint (i : Fin 5) (a z : ℂ) := (S.thin i).view (triple a 0 z)
def thinAxis (i : Fin 5) (p : W) := S.thinPoint i (E p.2) p.1
def thinNode (i : Fin 5) (z : ℂ) := S.thinPoint i 0 z

theorem thinPoint_eq (i : Fin 5) (a z b w) :
    S.thinPoint i a z = S.thinPoint i b w ↔ ∃ m n : ℤ, w = z + (m+n*S.τ) ∧
      b = E (n * S.localPeriod i.castSucc 0) * a := by
  let D := S.disc i.castSucc
  have hx : node (triple a 0 z) = 0 := by simp [node]
  have hy : node (triple b 0 w) = 0 := by simp [node]
  have hw : width i.castSucc = 1 := by simp [width]
  rw [thinPoint,thinPoint,S.thin_eq i hx hy]
  constructor
  · intro h
    obtain ⟨m,n,l,hl,hm⟩ := D.cluster hw (D.node_zero_mem hx) (D.node_zero_mem hy) hx
      (P := fun _ ↦ True) (h.mono fun _ hh ↦ ⟨hh,trivial⟩)
    obtain ⟨_,he,h₁,h₂⟩ := D.limiting_roll hl (D.node_zero_mem hx)
      (hm.mono fun _ hh ↦ ⟨hh.1,hh.2.1⟩)
    have ha : l ≠ 1 := fun e ↦ by simpa using h₁ e
    have hb : l ≠ -1 := fun e ↦ D.scale_ne n _ (by rw [← h₂ e,triple₁,mul_zero])
    obtain ⟨_,_⟩ := hl
    have hl' : l = 0 := by omega
    refine ⟨m,n,?_,?_⟩
    · simpa [Disc.roll,hl'] using (congrArg (fun x : ComplexModel ↦ x 2) he).symm
    · simpa [Disc.roll,hl',Disc.scale,Disc.multiplier,node] using
        (congrArg (fun x : ComplexModel ↦ x 0) he).symm
  · rintro ⟨m,n,rfl,rfl⟩
    exact D.meets_roll hw m n 0 (by decide) hx hy (by simp) (by simp)
      (by simp [Disc.roll,Disc.scale,Disc.multiplier,node])

theorem thin_other (i : Fin 5) (u z : ℂ) (hu : u ≠ 0) :
    (S.thin i).view (triple 0 u z) = S.thinPoint i (1/u) z := by
  have hx : node (triple 0 u z) = 0 := by simp [node]
  have hy : node (triple (1/u) 0 z) = 0 := by simp [node]
  exact (S.thin_eq i hx hy).mpr ((S.disc i.castSucc).meets_roll (by simp [width])
    0 0 (-1) (by decide) hx hy (by simp) (fun _ ↦ hu)
    (by simp [Disc.roll,Disc.scale,Disc.multiplier,node]))


theorem thinAxis_periodic (i : Fin 5) : Periodic (S.thinAxis i) := by
  refine periodic_plane (d := 1) one_ne_zero S.τ_im (S.localPeriod i.castSucc 0) ?_
  intro x y
  rw [thinAxis,thinAxis,S.thinPoint_eq]
  simp only [Complex.ofReal_one,mul_one,← E_add,E_eq]
  constructor
  · rintro ⟨m,n,hz,l,hw⟩
    exact ⟨m,n,l,by rw [hz]; ring,by rw [hw]; ring⟩
  · rintro ⟨m,n,l,hz,hw⟩
    exact ⟨m,n,by linear_combination hz,l,by linear_combination hw⟩

theorem thinNode_periodic (i : Fin 5) : Periodic (S.thinNode i) := by
  refine periodic_line (d := 1) one_ne_zero S.τ_im ?_
  intro x y
  rw [thinNode,thinNode,S.thinPoint_eq]
  simp only [mul_zero, and_true, Complex.ofReal_one,mul_one]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ by rw [sub_eq_iff_eq_add',add_comm x]

theorem thin_disjoint (i : Fin 5) : Disjoint (range (S.thinAxis i)) (range (S.thinNode i)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨z,h⟩
  obtain ⟨m,n,_,he⟩ := (S.thinPoint_eq i _ _ _ _).mp h
  exact E_ne _ (he.trans (mul_zero _))

theorem thinPoint_axis (i : Fin 5) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    S.thinPoint i a z ∈ range (S.thinAxis i) :=
  ⟨(z,Analysis.L a),by simp [thinAxis,E_L ha]⟩

theorem thin_axis_mem (i : Fin 5) {x} (hz : node x = 0) (h : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    (S.thin i).view x ∈ range (S.thinAxis i) := by
  rcases h with h|h
  · have he : x 1 = 0 := (mul_eq_zero.mp hz).resolve_left h
    have hp := S.thinPoint_axis i h (x 2)
    unfold thinPoint at hp
    rwa [← he,triple_e] at hp
  · have he : x 0 = 0 := (mul_eq_zero.mp hz).resolve_right h
    have hv := S.thin_other i _ (x 2) h
    rw [← he,triple_e] at hv
    rw [hv]
    exact S.thinPoint_axis i (one_div_ne_zero h) _

theorem thin_set (i : Fin 5) :
    S.endSet (some i.castSucc) = range (S.thinAxis i) ∪ range (S.thinNode i) := by
  let D := S.disc i.castSucc
  rw [S.endSet_eq (D.simpleFill (by simp [width]))
    (by simp only [fills,cuspFill,Fin.lastCases_castSucc,D,disc])]
  ext z
  constructor
  · rintro ⟨⟨⟩,x,_,hl,rfl⟩
    have hz : node x = 0 := not_ne_iff.mp hl
    by_cases h : x 0 ≠ 0 ∨ x 1 ≠ 0
    · exact Or.inl (S.thin_axis_mem i hz h)
    push Not at h
    refine Or.inr ⟨x 2,?_⟩
    change (S.thin i).view (triple 0 0 (x 2)) = (S.thin i).view x
    exact congrArg _ (triple_ext h.1.symm h.2.symm rfl)
  · have ht (a z) : node (triple a 0 z) = 0 := by simp [node]
    have hm (a z) : ∃ x, x ∈ D.nodal.domain ∧ x ∉ D.nodal.live ∧
        (S.thin i).view x = S.thinPoint i a z :=
      ⟨_,D.node_zero_mem (ht a z),fun h ↦ h (ht a z),rfl⟩
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨(),hm _ _⟩
    · exact ⟨(),hm _ _⟩


theorem thinAxis_along (i : Fin 5) : NormalChart.Along S.openPart (S.thinAxis i) ℂ := by
  refine (S.thin i).along axis axis_local
    (fun _ ↦ (S.disc i.castSucc).node_zero_mem (node_axis _)) ?_ ?_
  · intro y
    simp [axis,thinAxis,thinPoint]
  · intro p hp
    exact (S.thin_mem i hp).trans (by rw [node_axis])

theorem thinNode_along (i : Fin 5) : NormalChart.Along
    (S.openPart ∪ range (S.thinAxis i)) (S.thinNode i) W := by
  refine (S.thin i).along cross cross_local
    (fun y ↦ (S.disc i.castSucc).node_zero_mem (by simp [cross,node])) (fun _ ↦ rfl) ?_
  rintro ⟨z,a,c⟩ hp
  have he := S.thin_mem i (x := triple a c z) hp
  change (S.thin i).view (triple a c z) ∈ S.openPart ∪ range (S.thinAxis i) ↔ (a,c) ≠ (0,0)
  constructor
  · rintro h e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases h with h|h
    · exact (he.mp h) (by simp [node])
    · exact disjoint_left.mp (S.thin_disjoint i) h ⟨z,rfl⟩
  · intro h
    by_cases hn : node (triple a c z) = 0
    · exact Or.inr (S.thin_axis_mem i hn (show a ≠ 0 ∨ c ≠ 0 by
        simpa [imp_iff_not_or] using h))
    · exact Or.inl (he.mpr hn)

theorem thin_preserves [TopologicalSpace.MetrizableSpace S.Model] [OpenBound S.Model]
    (i : Fin 5) : Preserves S.openPart (S.endSet (some i.castSucc)) := by
  rw [S.thin_set i]
  exact ((S.thinAxis_periodic i).preserves (S.thinAxis_along i)).join
    ((S.thinNode_periodic i).preserves (S.thinNode_along i)) (S.thin_disjoint i)

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.thinPoint_eq
#print axioms S3xS3.Analysis.Six.thin_set
#print axioms S3xS3.Analysis.Six.thinAxis_periodic
#print axioms S3xS3.Analysis.Six.thinNode_periodic
#print axioms S3xS3.Analysis.Six.thin_preserves
