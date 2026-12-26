module
public import SimplyConnected
public import Prism
public import CochainFlux

/-! An invariant primitive over marked vectors, normalized on the zero section. -/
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

abbrev Vectors := S.active × (ℂ × ℂ)

instance active_connected : PathConnectedSpace S.active :=
  isPathConnected_iff_pathConnectedSpace.mp S.active_path

def marked : C(S.Vectors, S.Model) :=
  ⟨fun p ↦ S.embed (S.raw p.1.val p.2),
    S.marked_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p ↦ ⟨p.1.property,trivial⟩)⟩

def toPlane : C(S.active, ℂ) :=
  ⟨fun z ↦ S.baseT (S.raw z.val 0),continuousOn_iff_continuous_domRestrict.mp S.baseT_raw_cont⟩

def sectionMap : C(ℂ, S.Model) := ⟨S.zeroSection,S.zeroSection_cont⟩

def zeroMark : C(S.active, S.Vectors) := (.id _ : C(S.active,S.active)).prodMk (.const _ 0)

def markAt (z : S.active) : C(W, S.Vectors) :=
  (ContinuousMap.const _ z).prodMk (.id _)

def advance (v : Vec 4) : C(S.Vectors, S.Vectors) :=
  ⟨fun p ↦ (p.1, p.2 + S.vector p.1.val.val v), continuous_fst.prodMk
    (continuous_snd.add ((S.vector_cont v).comp (continuous_subtype_val.comp continuous_fst)))⟩

theorem marked_advance (v : Vec 4) (x) : S.marked (S.advance v x) = S.marked x :=
  congrArg S.embed (S.raw_period _ _ _)

theorem advance_add (v w : Vec 4) (x : S.Vectors) :
    S.advance (v+w) x = S.advance w (S.advance v x) := by
  refine Prod.ext rfl ?_
  change x.2 + S.vector _ (v+w) = x.2 + S.vector _ v + S.vector _ w
  rw [vector,vector,vector,map_add,add_assoc]
  rfl

theorem advance_zero (x) : S.advance 0 x = x := by simp [advance,vector]

theorem advance_comm (v w : Vec 4) (x) :
    S.advance v (S.advance w x) = S.advance w (S.advance v x) := by
  rw [← S.advance_add,← S.advance_add,add_comm]

theorem active_change (g : Γ) (z : S.active) : baseMap g.val z.val ∈ S.active := by
  rw [S.active_iff _ (S.fibreMap g z.val.val 0), S.raw_smul]
  exact z.property

def actBase (g : Γ) : C(S.active, S.active) :=
  ⟨fun z ↦ ⟨baseMap g.val z.val,S.active_change g z⟩,
    ((baseMap g.val).continuous.comp continuous_subtype_val).subtype_mk _⟩

def act (g : Γ) : C(S.Vectors, S.Vectors) where
  toFun x := (S.actBase g x.1,S.fibreMap g x.1.val.val x.2)
  continuous_toFun := by
    refine ((S.actBase g).continuous.comp continuous_fst).prodMk ?_
    exact ((S.deckOverlap g).lift.continuous.snd.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).congr
        (fun x ↦ congrArg Prod.snd (S.lift_eq g x.1.val x.2))

theorem marked_act (g : Γ) (x) : S.marked (S.act g x) = S.marked x :=
  congrArg S.embed (S.raw_smul g _ _)

theorem toPlane_act (g : Γ) (z) : S.toPlane (S.actBase g z) = S.toPlane z := by
  have h := S.raw_smul g z.val 0
  rw [S.fibre_zero] at h
  exact congrArg S.baseT h

def gen (j : Fin 6) : Γ := ⟨generator j,generator_mem j⟩

theorem act_advance (j : Fin 6) (v : Vec 4) (x) :
    S.act (gen j) (S.advance v x) = S.advance (B j *ᵥ v) (S.act (gen j) x) := by
  let z := x.1.val
  refine Prod.ext rfl ?_
  change S.fibreMap (gen j) z.val (x.2 + S.vector z.val v) =
    S.fibreMap (gen j) z.val x.2 + S.vector (mob (generator j) z.val) (B j *ᵥ v)
  unfold gen
  rw [S.fibreMap_generator,← S.transport j z.property]
  exact map_add (shearEquiv (botRow_ne _ z.property) _) _ _

def expand : C(I × S.Vectors, S.Model) :=
  S.marked.comp ⟨fun p ↦ (p.2.1,p.1.val • p.2.2),continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp continuous_fst).smul continuous_snd.snd)⟩

theorem expand_act (g : Γ) : along S.expand (S.act g) = S.expand := by
  apply ContinuousMap.ext
  rintro ⟨t,z,w⟩
  change S.embed (S.raw (baseMap g.val z.val) (t.val • S.fibreMap g z.val.val w)) =
    S.embed (S.raw z.val (t.val • w))
  have h : S.fibreMap g z.val.val (t.val • w) = t.val • S.fibreMap g z.val.val w := by
    exact map_smul ((shearEquiv (botRow_ne g.val z.val.property) (S.twist g z.val.val)).restrictScalars ℝ)
      t.val w
  rw [← h,S.raw_smul]

structure RadialPrimitive (ω : Two S.Model G) where
  b : One S.Vectors G
  plane : One ℂ G
  main : Primitive ω S.marked b
  origin : Primitive ω S.sectionMap plane
  atZero : pull S.zeroMark b = pull S.toPlane plane
  invariant : ∀ g, pull (S.act g) b = b

theorem radial_primitive {ω : Two S.Model G} (hω : Solvable ω) :
    Nonempty (S.RadialPrimitive ω) := by
  obtain ⟨p,hp⟩ := hω ℂ S.sectionMap
  let f := S.toPlane.comp (ContinuousMap.fst : C(S.Vectors,S.active))
  have e₀ : slice S.expand 0 = S.sectionMap.comp f := by
    apply ContinuousMap.ext
    intro x
    change S.marked (x.1,(0:ℝ) • x.2) = S.zeroSection (S.baseT (S.raw x.1.val 0))
    rw [zero_smul,S.zeroSection_raw _ x.1.property]
    rfl
  have e₁ : slice S.expand 1 = S.marked := by
    apply ContinuousMap.ext
    intro x
    change S.marked (x.1,(1:ℝ) • x.2) = _
    rw [one_smul]
  refine ⟨move ω S.expand (pull f p),p,?_,hp,?_,?_⟩
  · have h := hp.pull f
    rw [← e₀] at h
    exact e₁ ▸ hω.move S.expand h
  · rw [move_fixed _ _ _ _ (by
      intro t z
      change S.marked (z,t.val • (0 : ℂ × ℂ)) = S.marked (z,(0:ℝ) • (0 : ℂ × ℂ))
      rw [smul_zero,smul_zero])]
    rfl
  · intro g
    have h : f.comp (S.act g) = f := ContinuousMap.ext (fun x ↦ S.toPlane_act g x.1)
    rw [move_pull, S.expand_act,
      show pull (S.act g) (pull f p) = pull f p from
        congrArg (fun F : C(S.Vectors,ℂ) ↦ pull F p) h]

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.act_advance
#print axioms S3xS3.Analysis.Six.radial_primitive
