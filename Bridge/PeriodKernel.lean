module
public import VectorLift

/-! The subgroup of periods killed in a covering and descent to the regular core. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period

namespace Six
variable (S : Six)

theorem vector_cont (v : Vec 4) : Continuous (fun z : U => S.vector z.val v) := by
  have hs : Continuous (fun z : U => S.σ z.val) :=
    S.σ_analytic.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  exact continuous_const.prodMk ((continuous_const.sub
    (continuous_subtype_val.mul continuous_const)).add (continuous_const.mul hs))

theorem raw_period (z : U) (w : ℂ × ℂ) (v : Vec 4) :
    S.raw z (w + S.vector z.val v) = S.raw z w := by
  symm
  apply (S.raw_eq_same _ _ _).mpr
  rw [neg_add_cancel_left]
  exact ⟨v,rfl⟩

namespace VectorLift
variable {S} {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model} (L : S.VectorLift p)

/-- Periods on which the chosen lift closes. -/
def killed : AddSubgroup (Vec 4) where
  carrier := {v | ∀ z ∈ S.active, ∀ w, L.get z (w + S.vector z.val v) = L.get z w}
  zero_mem' := by intro z _ w; simp [vector]
  add_mem' := by
    intro u v hu hv z hz w
    rw [show S.vector z.val (u+v) = S.vector z.val u + S.vector z.val v from map_add _ _ _,
      ← add_assoc,hv z hz,hu z hz]
  neg_mem' := by
    intro u hu z hz w
    have h := hu z hz (w + S.vector z.val (-u))
    rw [show S.vector z.val (-u) = -S.vector z.val u from map_neg _ _,add_assoc,
      neg_add_cancel,add_zero] at h
    rw [show S.vector z.val (-u) = -S.vector z.val u from map_neg _ _]
    exact h.symm

theorem shift {v} (hv : v ∈ L.killed) {z} (hz : z ∈ S.active) (w : ℂ × ℂ) :
    L.get z (w + S.vector z.val v) = L.get z w := hv z hz w

/-- Equality over one marked fibre at a single vector propagates over the
connected vector bundle. No choice of connecting paths enters the result. -/
theorem kill {v : Vec 4} {z} (hz : z ∈ S.active) {w : ℂ × ℂ}
    (he : L.get z (w + S.vector z.val v) = L.get z w) : v ∈ L.killed := by
  let a := fun b : U × (ℂ × ℂ) => (b.1,b.2 + S.vector b.1.val v)
  have hc : Continuous a := continuous_fst.prodMk (continuous_snd.add
    ((S.vector_cont v).comp continuous_fst))
  have h := L.cover.eqOn_of_comp_eqOn S.vectors_connected
    (L.cont.comp hc.continuousOn fun _ h => ⟨h.1,trivial⟩) L.cont
  have hp : EqOn (p ∘ ((fun b : U × (ℂ × ℂ) => L.get b.1 b.2) ∘ a))
      (p ∘ (fun b : U × (ℂ × ℂ) => L.get b.1 b.2)) S.vectors := by
    intro b hb
    simp only [Function.comp_apply,a,L.proj _ hb.1,S.raw_period]
  intro t ht u
  exact h hp (a := (z,w)) ⟨hz,trivial⟩ he (x := (t,u)) ⟨ht,trivial⟩

theorem kill_zero {v : Vec 4} {z} (hz : z ∈ S.active)
    (he : L.get z (S.vector z.val v) = L.get z 0) : v ∈ L.killed :=
  L.kill hz (w := 0) (by rw [zero_add]; exact he)

theorem respects (h : ∀ v, v ∈ L.killed) {z t} (hz : z ∈ S.active) (ht : t ∈ S.active)
    {w u} (he : S.raw t u = S.raw z w) : L.get t u = L.get z w := by
  obtain ⟨g,hg,v,hv⟩ := (S.raw_eq z t w u).mp he
  have hh : S.fibreMap g z w + S.vector t.val v = u := by
    change S.vector t.val v = _ at hv
    rw [hv,add_neg_cancel_left]
  exact (congrArg (L.get t) hh.symm).trans
    ((L.shift (h v) ht _).trans (L.get_change hz ht g hg w))

theorem descend (h : ∀ v, v ∈ L.killed) :
    ∃ f : S.Regular → Y, ContinuousOn f S.coreSet ∧ ∀ u ∈ S.coreSet, p (f u) = S.embed u := by
  choose t u ht using S.raw_surj
  let f := fun x => L.get (t x) (u x)
  have eq (z) (hz : z ∈ S.active) (w) : f (S.raw z w) = L.get z w := by
    have ha : t (S.raw z w) ∈ S.active := by
      rw [S.active_iff _ (u _),ht]
      exact hz
    exact L.respects h hz ha (ht _)
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨z,w,rfl⟩ := S.raw_surj x
    have hz : z ∈ S.active := hx
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,← S.raw_local.map_nhds_eq (z,w),tendsto_map'_iff,eq z hz]
    refine (L.get_at hz w).tendsto.congr' ?_
    filter_upwards [S.vectors_open.eventually_mem (show (z,w) ∈ S.vectors from
      ⟨hz,trivial⟩)] with a ha
    exact (eq _ ha.1 a.2).symm
  · intro x hx
    obtain ⟨z,w,rfl⟩ := S.raw_surj x
    rw [eq z hx,L.proj z hx]

end VectorLift
end Six

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.VectorLift.kill
#print axioms S3xS3.Analysis.Six.VectorLift.descend
