module
public import RadialPrimitive
public import S3xS3.Decagon.Alternating

/-! The alternating pairing on fibre periods, independent of the mark. -/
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

def translation (z : S.active) (v : Vec 4) : C(W,W) :=
  ⟨fun w ↦ w + S.vector z.val.val v,continuous_id.add continuous_const⟩

theorem trans_comm (z : S.active) (v w : Vec 4) (x) :
    S.translation z v (S.translation z w x) = S.translation z w (S.translation z v x) :=
  add_right_comm _ _ _

theorem trans_add (z : S.active) (v w : Vec 4) :
    S.translation z (v+w) = (S.translation z v).comp (S.translation z w) := by
  apply ContinuousMap.ext
  intro x
  change x + S.vector z.val.val (v+w) = x + S.vector z.val.val w + S.vector z.val.val v
  rw [vector,vector,vector,map_add,add_assoc,add_comm (periodHom _ _ _ w)]

theorem mark_translation (z : S.active) (v : Vec 4) (x) :
    (S.marked.comp (S.markAt z)) (S.translation z v x) = (S.marked.comp (S.markAt z)) x :=
  S.marked_advance v (z,x)

namespace RadialPrimitive
variable {S} {ω : Two S.Model G} (P : S.RadialPrimitive ω)

/-- Pullback to a vector fibre with its translations. -/
def fibre (z : S.active) := pull (S.markAt z) P.b

theorem fibre_primitive (z : S.active) :
    Primitive ω (S.marked.comp (S.markAt z)) (P.fibre z) := P.main.pull _

theorem exists_flux (z : S.active) (v w : Vec 4) :
    ∃ k, Flux (P.fibre z) (S.translation z v) (S.translation z w) k :=
  (P.fibre_primitive z).flux (S.mark_translation z v) (S.mark_translation z w) (S.trans_comm z v w)

def value (z : S.active) (v w : Vec 4) := (P.exists_flux z v w).choose

theorem flux (z : S.active) (v w : Vec 4) :
    Flux (P.fibre z) (S.translation z v) (S.translation z w) (P.value z v w) :=
  (P.exists_flux z v w).choose_spec

theorem value_neg (z : S.active) (v w : Vec 4) :
    P.value z w v = -P.value z v w := (P.flux z w v).unique (P.flux z v w).symm

theorem value_self (z : S.active) (v : Vec 4) : P.value z v v = 0 := by
  obtain ⟨_,_,ha,-⟩ := P.flux z v v
  exact (P.flux z v v).unique (.self ha)

theorem value_add (z : S.active) (u v w : Vec 4) :
    P.value z (u+v) w = P.value z u w + P.value z v w := by
  apply (P.flux z (u+v) w).unique
  rw [S.trans_add]
  exact (P.flux z u w).comp (P.flux z v w) (S.trans_comm z v w)

theorem value_eq (z t : S.active) (v w : Vec 4) : P.value z v w = P.value t v w := by
  let _ := contract_I
  let p := PathConnectedSpace.somePath z t
  let F : C(I × (ℂ × ℂ), S.Vectors) := p.toContinuousMap.prodMap (.id _)
  let T (u : Vec 4) : C(I × (ℂ × ℂ), I × (ℂ × ℂ)) :=
    ⟨fun x ↦ (x.1,S.translation (p x.1) u x.2),continuous_fst.prodMk
      (continuous_snd.add ((S.vector_cont u).comp
        (continuous_subtype_val.comp (p.continuous.comp continuous_fst))))⟩
  have he (u x) : (S.marked.comp F) (T u x) = (S.marked.comp F) x := S.marked_advance u (F x)
  obtain ⟨k,hk⟩ := (P.main.pull F).flux (he v) (he w)
    (fun x ↦ Prod.ext rfl (S.trans_comm (p x.1) v w x.2))
  have h (s : I) : P.value (p s) v w = k := by
    let j : C(W,I × (ℂ × ℂ)) := (ContinuousMap.const _ s).prodMk (.id _)
    have h₁ : Rel (P.fibre (p s)) (pull F P.b) j 0 := Rel.zero.mpr rfl
    exact (P.flux _ v w).unique (hk.pull h₁ (fun x ↦ rfl) (fun x ↦ rfl) (S.trans_comm _ v w))
  simpa only [Path.source,Path.target] using (h 0).trans (h 1).symm

theorem value_invariant (z : S.active) (i : Fin 6) (v w : Vec 4) :
    P.value z (B i *ᵥ v) (B i *ᵥ w) = P.value z v w := by
  let g := gen i
  let t := S.actBase g z
  let f := (ContinuousMap.snd : C(S.Vectors,W)).comp ((S.act g).comp (S.markAt z))
  have hf : Rel (P.fibre z) (P.fibre t) f 0 := by
    apply Rel.zero.mpr
    exact congrArg (pull (S.markAt z)) (P.invariant g)
  have he (u x) : f (S.translation z u x) = S.translation t (B i *ᵥ u) (f x) :=
    congrArg Prod.snd (S.act_advance i u (z,x))
  rw [P.value_eq z t (B i *ᵥ v)]
  exact ((P.flux t _ _).pull hf (he v) (he w) (S.trans_comm z v w)).unique (P.flux z v w)

theorem zero_of_wide (z : S.active) (h : P.value z (e₁ + S.angle.j • v₆) e₂ = 0)
    (t : S.active) (v w : Vec 4) : P.value t v w = 0 := by
  rw [P.value_eq t z]
  exact alternating_zero (P.value z) (P.value_add z) (P.value_neg z) (P.value_self z)
    (P.value_invariant z) S.angle.j h v w

end RadialPrimitive

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.RadialPrimitive.value_eq
#print axioms S3xS3.Analysis.Six.RadialPrimitive.value_invariant
#print axioms S3xS3.Analysis.Six.RadialPrimitive.zero_of_wide
