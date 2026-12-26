module
public import WideCycle

/-! Logarithmic winding kills the last period. The compact analytic threefold is simply connected. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex.TriangleGroup UpperHalfPlane Filter Set
open scoped Topology MatrixGroups
local notation "U" => upperHalfPlaneSet

open Decagon Decagon.Period

namespace Six
variable {S : Six}

namespace Ordinary
variable (D : S.Ordinary)

def mark (q : ℂ) := halfPlane (ofComplex (D.ψ q))

theorem mark_eq {q} (hq : q ∈ D.dom) : (D.mark q).val = D.ψ q :=
  coe_of_mem (D.inv _ hq).2.2.1

theorem mark_cont : ContinuousOn D.mark D.dom := by
  refine halfPlane.continuous.comp_continuousOn ?_
  exact (show ContinuousOn ofComplex U from fun _ h =>
    (mdifferentiableAt_ofComplex h).continuousAt.continuousWithinAt).comp
    (fun q hq => (D.inv q hq).1.continuousAt.continuousWithinAt)
    (fun q hq => (D.inv q hq).2.2.1)

theorem mark_raw {q} (hq : q ∈ D.dom) (w) : S.raw (D.mark q) w = D.fibre q w := by
  rw [fibre,S.uniform_apply (x := triple (D.ψ q) w.1 w.2) (D.inv _ hq).2.2.1]
  exact congrArg (fun a => S.raw a w) (Subtype.ext (D.mark_eq hq))

theorem mark_active {q} (hq : q ∈ D.dom) (hn : q ≠ 0) : D.mark q ∈ S.active := by
  change S.baseX (S.raw (D.mark q) 0) ≠ 0
  rwa [D.mark_raw hq,D.fibre_base hq]

def lifted (u : ℂ) := D.shift (E u) u 0

theorem lifted_eq {u} (hu : E u ∈ D.dom) :
    S.raw (D.mark (E u)) (D.lifted u) = D.translated (triple (E u) 0 0) := by
  rw [D.mark_raw hu]
  obtain ⟨n,hn⟩ := E_eq.mp (E_L (E_ne u))
  simp only [translated,triple₀,triple₁,triple₂,hn,D.shift_period hu]
  rfl

theorem lifted_cont : ContinuousOn D.lifted (E ⁻¹' D.dom) := by
  have hv : ContinuousOn D.v D.dom := fun _ h => (D.v_hol h).continuousAt.continuousWithinAt
  exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).prodMk
    (continuousOn_const.add (continuousOn_id.mul
      (hv.comp E_cont.continuousOn (fun _ h => h))))

theorem jump {u} (hu : E u ∈ D.dom) :
    D.lifted u + S.vector (D.mark (E u)).val e₂ = D.lifted (u+1) := by
  rw [D.mark_eq hu]
  apply Prod.ext <;> simp [lifted,shift,vector,periodHom,period,e₂,E_add,E_one,v] <;> ring

end Ordinary

namespace VectorLift
variable {Y : Type*} [TopologicalSpace Y] {p : Y → S.Model} (L : S.VectorLift p)

/-- Winding one in the logarithmic translation kills the second vertical period. -/
theorem kill_e₂ : e₂ ∈ L.killed := by
  let D := S.ordinary
  obtain ⟨w,hw⟩ := small_turn D.pos
  let u := fun s : ℝ => w + (s:ℂ)
  have hu : Continuous u := continuous_const.add Complex.continuous_ofReal
  have hq (s : ℝ) : E (u s) ∈ D.dom := turn_ball hw s
  let g := fun s : ℝ => triple (E (u s)) 0 0
  let f := fun s : ℝ => L.get (D.mark (E (u s))) (D.lifted (u s))
  have hg : Continuous g := triple_cont (E_cont.comp hu) continuous_const continuous_const
  have hf : Continuous f :=
    L.cont.comp_continuous ((D.mark_cont.comp_continuous (E_cont.comp hu) hq).prodMk
      (D.lifted_cont.comp_continuous hu hq)) (fun s => ⟨D.mark_active (hq s) (E_ne _),trivial⟩)
  have hf' (s : ℝ) : p (f s) = S.central.view (g s) := by
    rw [S.central.onLive _ (hq s) (E_ne (u s))]
    exact (L.proj _ (D.mark_active (hq s) (E_ne _)) _).trans
      (congrArg S.embed (D.lifted_eq (hq s)))
  have he : g 0 = g 1 := by simp [g,u,E_add,E_one]
  have h := S.central.closes L.cover (ordinary_radial D.pos).invariant hg hq he
    (fun _ => rfl) hf hf'
  apply L.kill (v := e₂) (D.mark_active hw (E_ne _)) (w := D.lifted w)
  rw [D.jump hw]
  simp only [f,u,Complex.ofReal_one,Complex.ofReal_zero,add_zero,E_add,E_one,E_zero,mul_one] at h
  exact h

theorem all (v : Vec 4) : v ∈ L.killed := by
  have he : liftBase ![v 0,v 1] + v 2 • e₁ + v 3 • e₂ = v := by
    funext i
    fin_cases i <;> simp [liftBase,e₁,e₂]
  exact he ▸ L.killed.add_mem (L.killed.add_mem (L.horizontal _)
    (L.killed.zsmul_mem L.kill_e₁ (v 2))) (L.killed.zsmul_mem L.kill_e₂ (v 3))

end VectorLift

variable (S)

theorem simply : SimplyConnectedSpace S.Model := by
  apply S.simply_of_lift (S.zeroSection 0)
  intro Y _ p hp y hy
  obtain ⟨L⟩ := S.vector_lift hp hy
  exact L.descend L.all

end Six


theorem simply_connected_volume_model :
    ∃ S : Six, SimplyConnectedSpace S.Model ∧ CompactSpace S.Model ∧ T2Space S.Model ∧
      SecondCountableTopology S.Model ∧ HasTrivialCanonicalBundle S.Model := by
  obtain ⟨S⟩ := Six.exists_six
  exact ⟨S,S.simply,S.compact,S.model_hausdorff,S.model_second_countable,S.volume⟩

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Six.VectorLift.kill_e₂
#print axioms S3xS3.Analysis.Six.VectorLift.all
#print axioms S3xS3.Analysis.Six.simply
#print axioms S3xS3.Analysis.simply_connected_volume_model
