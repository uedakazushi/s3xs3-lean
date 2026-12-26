module
public import RadialPrimitive

/-! Deck transformations and lattice translations on the marked vector space. -/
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

theorem act_one (x : S.Vectors) : S.act 1 x = x := by
  refine Prod.ext (Subtype.ext (halfPlane.symm.injective ?_)) ?_
  · change halfPlane.symm (baseMap (1 : Γ).val x.1.val) = _
    rw [baseMap_smul,Subgroup.coe_one,one_smul]
  · exact S.fibreMap_one _ _

theorem act_mul (g h : Γ) (x : S.Vectors) : S.act (g*h) x = S.act g (S.act h x) := by
  refine Prod.ext (Subtype.ext (halfPlane.symm.injective ?_)) ?_
  · change halfPlane.symm (baseMap (g*h).val x.1.val) =
      halfPlane.symm (baseMap g.val (baseMap h.val x.1.val))
    rw [baseMap_smul,Subgroup.coe_mul,mul_smul,baseMap_smul,baseMap_smul]
  · exact S.fibreMap_mul g h x.1.val.property x.2

theorem act_zero (g : Γ) (z) : S.act g (S.zeroMark z) = S.zeroMark (S.actBase g z) :=
  Prod.ext rfl (S.fibre_zero _ _)

theorem act_cancel (g h : Γ) (z : S.active) (he : S.actBase g z = S.actBase h z) : g = h := by
  apply IsCancelSMul.right_cancel' g h (halfPlane.symm z.val)
  exact (baseMap_smul g.val z.val).symm.trans
    ((congrArg (fun t : S.active ↦ halfPlane.symm t.val) he).trans (baseMap_smul h.val z.val))

theorem vector_injective (z : U) : Function.Injective (S.vector z.val) := by
  intro v w he
  have h := (periodEquiv (show 0 < z.val.im from z.property).ne' S.τ_im (S.σ z.val)).injective
    ((integer_period _ _ _ v).trans (he.trans (integer_period _ _ _ w).symm))
  funext i
  exact_mod_cast (show (v i : ℝ) = (w i : ℝ) from congrFun h i)

theorem advance_cancel (x : S.Vectors) {v w} (he : S.advance v x = S.advance w x) : v = w :=
  S.vector_injective x.1.val (add_left_cancel (congrArg Prod.snd he :
    x.2 + S.vector x.1.val.val v = x.2 + S.vector x.1.val.val w))

def unmark : C(S.Vectors,U × (ℂ × ℂ)) :=
  ⟨fun x ↦ (x.1.val,x.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩

def regularPoint (x : S.Vectors) := S.raw x.1.val x.2

theorem regularPoint_advance (v x) : S.regularPoint (S.advance v x) = S.regularPoint x :=
  S.raw_period _ _ _

theorem regularPoint_act (g x) : S.regularPoint (S.act g x) = S.regularPoint x :=
  S.raw_smul g _ _

theorem unique_lift {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f g : C(Y,S.Vectors)} (h : ∀ y, S.regularPoint (f y) = S.regularPoint (g y))
    (y : Y) (he : f y = g y) : f = g := by
  let p := fun a : U × (ℂ × ℂ) ↦ S.raw a.1 a.2
  have ha := (T2Space.isSeparatedMap p).eq_of_comp_eq S.raw_local.isLocallyInjective
    (S.unmark.continuous.comp f.continuous) (S.unmark.continuous.comp g.continuous)
    (funext h) y (congrArg S.unmark he)
  apply ContinuousMap.ext
  intro a
  have he' : S.unmark (f a) = S.unmark (g a) := congrFun ha a
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (congrArg (Prod.snd : U × (ℂ × ℂ) → ℂ × ℂ) he')

theorem regularPoint_eq {x y : S.Vectors} (h : S.regularPoint x = S.regularPoint y) :
    ∃ (g : Γ) (v : Vec 4), x = S.advance v (S.act g y) := by
  obtain ⟨g,hg,v,hv⟩ := (S.raw_eq _ _ _ _).mp h
  refine ⟨g,v,Prod.ext (Subtype.ext hg.symm) ?_⟩
  change x.2 = S.fibreMap g y.1.val.val y.2 + S.vector (baseMap g.val y.1.val).val v
  rw [hg]
  change S.vector x.1.val.val v = _ at hv
  rw [hv,add_neg_cancel_left]

theorem relabel (g : Γ) (v : Vec 4) :
    ∃ w, ∀ x, S.act g (S.advance v x) = S.advance w (S.act g x) := by
  let x := Classical.arbitrary S.Vectors
  obtain ⟨h,w,he⟩ := S.regularPoint_eq (x := S.act g (S.advance v x)) (y := S.act g x)
    (by rw [S.regularPoint_act,S.regularPoint_act,S.regularPoint_advance])
  have hh : h = 1 := S.act_cancel h 1 (S.act g x).1 <|
    (congrArg Prod.fst he).symm.trans (congrArg Prod.fst (S.act_one (S.act g x))).symm
  rw [hh,S.act_one] at he
  have hfg : (S.act g).comp (S.advance v) = (S.advance w).comp (S.act g) := by
    apply S.unique_lift _ x he
    intro t
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,S.regularPoint_act,
      S.regularPoint_advance,S.regularPoint_advance,S.regularPoint_act]
  exact ⟨w,fun t ↦ DFunLike.congr_fun hfg t⟩


theorem relabel_back (g : Γ) (v : Vec 4) :
    ∃ w, ∀ x, S.act g (S.advance w x) = S.advance v (S.act g x) := by
  obtain ⟨w,hw⟩ := S.relabel g⁻¹ v
  refine ⟨w,fun x ↦ ?_⟩
  have he := hw (S.act g x)
  rw [← S.act_mul,inv_mul_cancel,S.act_one] at he
  rw [← he,← S.act_mul,mul_inv_cancel,S.act_one]

include S in
theorem relabel_back_gen (j : Fin 6) (v : Vec 4) : ∃ w, B j *ᵥ w = v := by
  let x := Classical.arbitrary S.Vectors
  obtain ⟨w,hw⟩ := S.relabel_back (gen j) v
  exact ⟨w,S.advance_cancel (S.act (gen j) x) ((S.act_advance j w x).symm.trans (hw x))⟩

namespace RadialPrimitive
variable {S} {ω : Two S.Model G} (P : S.RadialPrimitive ω)

def delta (v : Vec 4) : One S.Vectors G := pull (S.advance v) P.b - P.b

theorem delta_closed (v) : Closed (P.delta v) := P.main.compare P.main _ (S.marked_advance v)

theorem delta_back (g : Γ) (v) : ∃ w, pull (S.act g) (P.delta v) = P.delta w := by
  obtain ⟨w,h⟩ := S.relabel_back g v
  refine ⟨w,?_⟩
  have he : (S.advance v).comp (S.act g) = (S.act g).comp (S.advance w) :=
    ContinuousMap.ext (fun x ↦ (h x).symm)
  change pull ((S.advance v).comp (S.act g)) P.b - pull (S.act g) P.b =
    pull (S.advance w) P.b - P.b
  rw [he,P.invariant]
  exact congrArg (fun b ↦ pull (S.advance w) b - P.b) (P.invariant g)

end RadialPrimitive

end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.vector_injective
#print axioms S3xS3.Analysis.Six.unique_lift
#print axioms S3xS3.Analysis.Six.relabel_back
#print axioms S3xS3.Analysis.Six.RadialPrimitive.delta_back
