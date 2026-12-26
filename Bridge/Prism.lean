module
public import UniversalTwo

/-! Natural transport of primitives by the two triangles of a square. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.Hurewicz.Chains
open SphereSixComplex.StandardCircleHomologyLiftDegree
open scoped Topology ContinuousMap

namespace Cochains

local notation "I" => unitInterval
variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup G]

def along (H : C(I × X, Y)) (g : C(Z, X)) : C(I × Z, Y) :=
  H.comp ((ContinuousMap.id I).prodMap g)

def prism (ω : Two Y G) (H : C(I × X, Y)) : One X G := fun p ↦
  ω ((along H p).comp upperTriangleMap) - ω ((along H p).comp lowerTriangleMap)

theorem δ_add (b c : One X G) (σ : C(simplex 2, X)) :
    δ (b + c) σ = δ b σ + δ c σ := by
  simp only [δ, Pi.add_apply]
  abel

theorem δ_prism_of_primitive {ω : Two Y G} {H : C(I × X, Y)} {b : One (I × X) G}
    (hb : Primitive ω H b) (σ : C(simplex 2, X)) :
    δ (prism ω H) σ = ω ((slice H 1).comp σ) - ω ((slice H 0).comp σ) := by
  let F := ContinuousMap.id (I × X)
  have hp : prism ω H =
      (pull (slice F 1) b - pull (slice F 0) b) - grad (fun x ↦ b (track F x)) := by
    funext p
    let P := along F p
    change ω (H.comp (P.comp upperTriangleMap)) - ω (H.comp (P.comp lowerTriangleMap)) = _
    rw [← hb, ← hb]
    exact square b P
  rw [hp, δ_sub, grad_closed, sub_zero, δ_sub, δ_pull, δ_pull, hb, hb]
  rfl

theorem contract_I : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩

theorem Solvable.δ_prism {ω : Two Y G} (hω : Solvable ω)
    (H : C(I × X, Y)) (σ : C(simplex 2, X)) :
    δ (prism ω H) σ = ω ((slice H 1).comp σ) - ω ((slice H 0).comp σ) := by
  let _ : ContractibleSpace I := contract_I
  let _ : ContractibleSpace (simplex 2) := simplex_contractible 2
  obtain ⟨b,hb⟩ := hω _ (along H σ)
  exact δ_prism_of_primitive hb (.id _)

def stationary (f : C(X, Y)) : C(I × X, Y) := f.comp .snd

/-- Subtract the stationary prism, so that transport is literally the identity
on every fixed subspace even on unnormalized singular cochains. -/
def move (ω : Two Y G) (H : C(I × X, Y)) (b : One X G) : One X G :=
  b + (prism ω H - prism ω (stationary (slice H 0)))

theorem Solvable.move {ω : Two Y G} (hω : Solvable ω)
    (H : C(I × X, Y)) {b : One X G} (hb : Primitive ω (slice H 0) b) :
    Primitive ω (slice H 1) (move ω H b) := by
  intro σ
  rw [Cochains.move, δ_add, δ_sub, hb, hω.δ_prism, hω.δ_prism]
  change ω ((slice H 0).comp σ) + (ω ((slice H 1).comp σ) - ω ((slice H 0).comp σ) -
    (ω ((slice H 0).comp σ) - ω ((slice H 0).comp σ))) = _
  abel

theorem move_pull (ω : Two Y G) (H : C(I × X, Y)) (b : One X G) (g : C(Z, X)) :
    pull g (move ω H b) = move ω (along H g) (pull g b) := rfl

theorem move_stationary (ω : Two Y G) (f : C(X, Y)) (b : One X G) :
    move ω (stationary f) b = b := by
  change b + (prism ω (stationary f) - prism ω (stationary f)) = b
  rw [sub_self, add_zero]

theorem move_fixed (ω : Two Y G) (H : C(I × X, Y)) (b : One X G) (g : C(Z, X))
    (h : ∀ t z, H (t,g z) = H (0,g z)) :
    pull g (move ω H b) = pull g b := by
  have he : along H g = stationary ((slice H 0).comp g) :=
    ContinuousMap.ext fun u ↦ h u.1 u.2
  rw [move_pull, he, move_stationary]

theorem Closed.transport {b : One Y G} (hb : Closed b) (H : C(I × X, Y)) :
    Cochains.pull (slice H 1) b - Cochains.pull (slice H 0) b = grad (fun x ↦ b (track H x)) := by
  funext p
  exact hb.square (along H p)

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.Solvable.move
#print axioms S3xS3.Analysis.Cochains.move_fixed
#print axioms S3xS3.Analysis.Cochains.Closed.transport
