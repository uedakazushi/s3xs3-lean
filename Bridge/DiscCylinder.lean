module
public import FibreFlux

/-! Logarithmic coordinates over a disc and vertical shifts. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period Matrix Cochains
open scoped ContinuousMap

structure Radius where
  r : ℝ
  pos : 0 < r

namespace Radius
variable (R : Radius)
local notation "W" => ℂ × ℂ

def disk := Metric.ball (0 : ℂ) R.r
def logs := {z : ℂ | E z ∈ R.disk}
abbrev Solid := R.disk × (ℂ × ℂ)
abbrev Cylinder := R.logs × (ℂ × ℂ)

theorem center : 0 ∈ R.disk := Metric.mem_ball_self R.pos

instance disk_contractible : ContractibleSpace R.disk :=
  (convex_ball (0 : ℂ) R.r).contractibleSpace ⟨0,R.center⟩

theorem logs_open : IsOpen R.logs := Metric.isOpen_ball.preimage E_cont

theorem logs_convex : Convex ℝ R.logs := by
  have he : R.logs = {z : ℂ | Real.log R.r / (-2 * Real.pi) < z.im} := by
    ext z
    change E z ∈ Metric.ball 0 R.r ↔ _
    rw [Metric.mem_ball,dist_zero_right,Wide.exp_norm,← Real.lt_log_iff_exp_lt R.pos]
    change _ ↔ _ < z.im
    rw [div_lt_iff_of_neg (by have := Real.pi_pos; linarith),mul_comm]
  rw [he]
  exact convex_halfSpace_im_gt _

instance logs_contractible : ContractibleSpace R.logs :=
  R.logs_convex.contractibleSpace (small_turn R.pos)

def q : C(R.logs,R.disk) :=
  ⟨fun z ↦ ⟨E z.val,z.property⟩,(E_cont.comp continuous_subtype_val).subtype_mk _⟩

theorem plus_one (z : R.logs) : z.val + 1 ∈ R.logs := by
  change E (z.val + 1) ∈ R.disk
  rw [E_add,E_one,mul_one]
  exact z.property

def wind : C(R.logs,R.logs) :=
  ⟨fun z ↦ ⟨z.val + 1,R.plus_one z⟩, (continuous_subtype_val.add continuous_const).subtype_mk _⟩

theorem q_wind (z) : R.q (R.wind z) = R.q z := by
  apply Subtype.ext
  change E (z.val+1) = E z.val
  rw [E_add,E_one,mul_one]

def turn : C(R.Cylinder,R.Cylinder) := R.wind.prodMap (.id _)

def down (s : C(R.logs,W)) : C(R.Cylinder,R.Solid) :=
  ⟨fun x ↦ (R.q x.1,x.2 - s x.1),
    (R.q.continuous.comp continuous_fst).prodMk
      (continuous_snd.sub (s.continuous.comp continuous_fst))⟩

def vert (d : C(R.disk,W)) : C(R.Cylinder,R.Cylinder) :=
  ⟨fun x ↦ (x.1,x.2 + d (R.q x.1)),continuous_fst.prodMk
    (continuous_snd.add (d.continuous.comp (R.q.continuous.comp continuous_fst)))⟩

def slide (d : C(R.disk,W)) : C(R.Solid,R.Solid) :=
  ⟨fun x ↦ (x.1,x.2 + d x.1),continuous_fst.prodMk
    (continuous_snd.add (d.continuous.comp continuous_fst))⟩

theorem vert_turn (d : C(R.disk,W)) (x) : R.vert d (R.turn x) = R.turn (R.vert d x) := by
  change (R.wind x.1,x.2 + d (R.q (R.wind x.1))) = (R.wind x.1,x.2 + d (R.q x.1))
  rw [R.q_wind]

theorem vert_comm (d e : C(R.disk,W)) (x) :
    R.vert d (R.vert e x) = R.vert e (R.vert d x) := by
  refine Prod.ext rfl ?_
  exact add_right_comm _ _ _

theorem down_turn (x) : R.down 0 (R.turn x) = R.down 0 x := by
  change (R.q (R.wind x.1),x.2 - (0 : ℂ × ℂ)) = (R.q x.1,x.2 - 0)
  rw [R.q_wind]

theorem down_vert (s : C(R.logs,W)) (d : C(R.disk,W)) (x) :
    R.down s (R.vert d x) = R.slide d (R.down s x) := by
  refine Prod.ext rfl ?_
  change x.2 + d (R.q x.1) - s x.1 = x.2 - s x.1 + d (R.q x.1)
  abel

theorem down_jump (s : C(R.logs,W)) (d : C(R.disk,W))
    (h : ∀ z, s (R.wind z) = s z + d (R.q z)) (x) :
    R.down s (R.vert d (R.turn x)) = R.down s x := by
  change (R.q (R.wind x.1),x.2 + d (R.q (R.wind x.1)) - s (R.wind x.1)) =
    (R.q x.1,x.2 - s x.1)
  rw [R.q_wind,h,add_sub_add_right_eq_sub]

def insert (z : R.logs) : C(W,R.Cylinder) :=
  (ContinuousMap.const _ z).prodMk (.id _)

theorem dense_off {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : C(R.Solid,Y)}
    (h : ∀ x : R.Solid, x.1.val ≠ 0 → f x = g x) (x) : f x = g x := by
  classical
  let p : ℂ → R.disk := fun q ↦ if h : q ∈ R.disk then ⟨q,h⟩ else x.1
  have hp : ∀ᶠ q in 𝓝 x.1.val, (p q).val = q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds x.1.property] with q hq
    simp [p,show q ∈ R.disk from hq]
  have hc : Tendsto p (𝓝 x.1.val) (𝓝 x.1) :=
    tendsto_subtype_rng.mpr (tendsto_id.congr' (hp.mono fun _ he ↦ he.symm))
  have ht := hc.prodMk_nhds (tendsto_const_nhds (x := x.2))
  by_cases hx : x.1.val = 0
  · rw [hx] at hp ht
    apply tendsto_nhds_unique_of_eventuallyEq
      ((f.continuous.tendsto x).comp (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))))
      ((g.continuous.tendsto x).comp (ht.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin, hp.filter_mono nhdsWithin_le_nhds] with q hq he
    exact h (p q,x.2) (by change (p q).val ≠ 0; rw [he]; exact hq)
  · exact h _ hx


theorem q_surj {q : R.disk} (h : q.val ≠ 0) : ∃ z, R.q z = q := by
  have hl : L q.val ∈ R.logs := by
    change E (L q.val) ∈ R.disk
    rw [E_L h]
    exact q.property
  exact ⟨⟨_,hl⟩,Subtype.ext (E_L h)⟩

theorem down_surj (s : C(R.logs,W)) {y : R.Solid} (h : y.1.val ≠ 0) :
    ∃ x, R.down s x = y := by
  obtain ⟨z,hz⟩ := R.q_surj h
  exact ⟨(z,y.2 + s z),Prod.ext hz (add_sub_cancel_right _ _)⟩

variable {M : Type} [TopologicalSpace M]

/-- A cylinder map factors through a solid disc of vectors after a shift of section. -/
def Caps (p : C(R.Cylinder,M)) (s : C(R.logs,W)) : Prop :=
  ∃ F : C(R.Solid,M), ∀ x, F (R.down s x) = p x

theorem slide_eq [T2Space M] {p : C(R.Cylinder,M)} {s : C(R.logs,W)}
    {F : C(R.Solid,M)} (hf : ∀ x, F (R.down s x) = p x)
    {d : C(R.disk,W)} (hd : ∀ x, p (R.vert d x) = p x) (y) :
    F (R.slide d y) = F y := by
  apply R.dense_off (f := F.comp (R.slide d)) (g := F) _ y
  intro x hx
  obtain ⟨x,rfl⟩ := R.down_surj s hx
  rw [ContinuousMap.comp_apply,← R.down_vert,hf,hf,hd]


variable {R} {G : Type} [AddCommGroup G] [T2Space M]
  {ω : Two M G} {p : C(R.Cylinder,M)} {b : One R.Cylinder G}

/-- The meridian commutes with all vertical shifts extending through the disc.
No choice of trivialization of the abelian extension is required on the core. -/
theorem Caps.flux {s : C(R.logs,W)} (hc : R.Caps p s)
    (hω : Solvable ω) (hb : Primitive ω p b) {d : C(R.disk,W)}
    (hd : ∀ x, p (R.vert d x) = p x) {u : C(R.Cylinder,R.Cylinder)}
    (hu : ∀ x, R.down s (u x) = R.down s x)
    (he : ∀ x, u (R.vert d x) = R.vert d (u x)) : Flux b u (R.vert d) 0 := by
  obtain ⟨F,hF⟩ := hc
  obtain ⟨c,hc⟩ := hω _ F
  obtain ⟨a,ha⟩ := hb.relate hc (R.down s) hF
  obtain ⟨t,ht⟩ := hc.relate hc (R.slide d) (R.slide_eq hF hd)
  have h₀ : Flux c (.id _) (R.slide d) 0 := .zero_left rfl ht (fun _ ↦ rfl)
  exact h₀.pull ha hu (R.down_vert s d) he

theorem Caps.first (hc : R.Caps p 0) (hω : Solvable ω) (hb : Primitive ω p b)
    {d : C(R.disk,W)} (hd : ∀ x, p (R.vert d x) = p x) :
    Flux b R.turn (R.vert d) 0 :=
  hc.flux hω hb hd R.down_turn (fun x ↦ (R.vert_turn d x).symm)

theorem Caps.second {s : C(R.logs,W)} (hc : R.Caps p s)
    (hω : Solvable ω) (hb : Primitive ω p b) {d e : C(R.disk,W)}
    (hd : ∀ x, p (R.vert d x) = p x)
    (hj : ∀ z, s (R.wind z) = s z + e (R.q z)) :
    Flux b ((R.vert e).comp R.turn) (R.vert d) 0 := by
  apply hc.flux hω hb hd (R.down_jump s e hj)
  intro x
  rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,← R.vert_turn,R.vert_comm]

theorem Caps.difference {s : C(R.logs,W)} (hc : R.Caps p s) (hc' : R.Caps p 0)
    (hω : Solvable ω) (hb : Primitive ω p b) {d e : C(R.disk,W)}
    (hd : ∀ x, p (R.vert d x) = p x) (he : ∀ x, p (R.vert e x) = p x)
    (hj : ∀ z, s (R.wind z) = s z + e (R.q z)) :
    Flux b (R.vert e) (R.vert d) 0 := by
  obtain ⟨k,hk⟩ := hb.flux he hd (R.vert_comm e d)
  have h := (hk.comp (hc'.first hω hb hd) (fun x ↦ (R.vert_turn d x).symm)).unique
    (hc.second hω hb hd hj)
  rw [add_zero] at h
  exact h ▸ hk

end Radius

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Radius.logs_convex
#print axioms S3xS3.Analysis.Radius.slide_eq
#print axioms S3xS3.Analysis.Radius.Caps.flux
#print axioms S3xS3.Analysis.Radius.Caps.difference
