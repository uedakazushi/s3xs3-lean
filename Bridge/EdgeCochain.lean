module
public import SphereSixComplex.Prerequisites.Topology.Hurewicz.ChainInverse

/-! Edge cochains, primitives and integration along paths. -/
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

abbrev One (X G : Type) [TopologicalSpace X] := C(I, X) → G
abbrev Two (X G : Type) [TopologicalSpace X] := C(simplex 2, X) → G

def pull (f : C(X, Y)) (b : One Y G) : One X G := fun p ↦ b (f.comp p)

def grad (a : X → G) : One X G := fun p ↦ a (p 1) - a (p 0)

def edge (σ : C(simplex 2, X)) (i : Fin 3) : C(I, X) :=
  (triangleFacePath σ i).toContinuousMap

def δ (b : One X G) : Two X G := fun σ ↦ b (edge σ 0) - b (edge σ 1) + b (edge σ 2)

def Closed (b : One X G) : Prop := ∀ σ, δ b σ = 0

def Primitive (ω : Two Y G) (f : C(X, Y)) (b : One X G) : Prop :=
  ∀ σ, δ b σ = ω (f.comp σ)

def Exact (b : One X G) : Prop := ∃ a : X → G, ∀ p, b p = grad a p

theorem edge_comp (f : C(X, Y)) (σ : C(simplex 2, X)) (i : Fin 3) :
    edge (f.comp σ) i = f.comp (edge σ i) := rfl

theorem δ_pull (f : C(X, Y)) (b : One Y G) (σ : C(simplex 2, X)) :
    δ (pull f b) σ = δ b (f.comp σ) := rfl

theorem δ_sub (b c : One X G) (σ : C(simplex 2, X)) :
    δ (b - c) σ = δ b σ - δ c σ := by
  simp only [δ, Pi.sub_apply]
  abel

theorem grad_closed (a : X → G) : Closed (grad a) := by
  intro σ
  change (a (triangleEdge12 σ 1) - a (triangleEdge12 σ 0)) -
    (a (triangleEdge02 σ 1) - a (triangleEdge02 σ 0)) +
    (a (triangleEdge01 σ 1) - a (triangleEdge01 σ 0)) = 0
  rw [Path.target, Path.source, Path.target, Path.source, Path.target, Path.source]
  abel

variable {ω : Two Z G} {f : C(Y, Z)} {b c : One Y G}

theorem Primitive.pull (hb : Primitive ω f b) (g : C(X, Y)) :
    Primitive ω (f.comp g) (pull g b) :=
  fun σ ↦ hb (g.comp σ)

theorem Primitive.sub (hb : Primitive ω f b) (hc : Primitive ω f c) :
    Closed (b - c) := by
  intro σ
  rw [δ_sub, hb, hc, sub_self]

theorem Primitive.adjust (hb : Primitive ω f b) (a : Y → G) :
    Primitive ω f (b - grad a) := by
  intro σ
  rw [δ_sub, hb, grad_closed, sub_zero]

theorem Closed.pull (hb : Closed b) (g : C(X, Y)) : Closed (pull g b) :=
  fun σ ↦ hb (g.comp σ)

theorem Closed.const (hb : Closed b) (x : Y) : b (ContinuousMap.const I x) = 0 := by
  have h := hb (ContinuousMap.const (simplex 2) x)
  change b (ContinuousMap.const I x) - b (ContinuousMap.const I x) +
    b (ContinuousMap.const I x) = 0 at h
  rwa [sub_self, zero_add] at h

theorem Closed.trans (hb : Closed b) {x y z : Y} (p : Path x y) (q : Path y z) :
    b (p.trans q).toContinuousMap = b p.toContinuousMap + b q.toContinuousMap := by
  have h := hb (concatSimplex p q)
  have he (σ : C(simplex 2, Y)) (i : Fin 3) :
      edge σ i = (simplexPath (σ.comp (simplexFace 1 i))).toContinuousMap := rfl
  unfold δ at h
  rw [he, he, he, concatSimplex_face_zero, concatSimplex_face_one, concatSimplex_face_two,
    simplexPath_pathSimplex, simplexPath_pathSimplex, simplexPath_pathSimplex] at h
  change b q.toContinuousMap - b (p.trans q).toContinuousMap + b p.toContinuousMap = 0 at h
  exact eq_of_sub_eq_zero (by rw [← neg_eq_zero]; convert h using 1; abel)

def slice (H : C(I × X, Y)) (t : I) : C(X, Y) :=
  H.comp ((ContinuousMap.const X t).prodMk (.id X))

def track (H : C(I × X, Y)) (x : X) : C(I, Y) :=
  H.comp ((ContinuousMap.id I).prodMk (.const I x))

theorem square (b : One Y G) (H : C(I × I, Y)) :
    δ b (H.comp upperTriangleMap) - δ b (H.comp lowerTriangleMap) =
      b (slice H 1) - b (slice H 0) - (b (track H 1) - b (track H 0)) := by
  have h0 : edge (H.comp upperTriangleMap) 0 = slice H 1 := by
    ext t
    change H (upperTriangleMap (simplexFace 1 0 (Convexity.StdSimplex.homeomorphI.symm t))) =
      H (1,t)
    simp [upperTriangle_face_zero]
  have h1 : edge (H.comp upperTriangleMap) 1 = edge (H.comp lowerTriangleMap) 1 := by
    ext t
    change H (upperTriangleMap (simplexFace 1 1 (Convexity.StdSimplex.homeomorphI.symm t))) =
      H (lowerTriangleMap (simplexFace 1 1 (Convexity.StdSimplex.homeomorphI.symm t)))
    rw [upperTriangle_face_one, lowerTriangle_face_one]
  have h2 : edge (H.comp upperTriangleMap) 2 = track H 0 := by
    ext t
    change H (upperTriangleMap (simplexFace 1 2 (Convexity.StdSimplex.homeomorphI.symm t))) =
      H (t,0)
    simp [upperTriangle_face_two]
  have h3 : edge (H.comp lowerTriangleMap) 0 = track H 1 := by
    ext t
    change H (lowerTriangleMap (simplexFace 1 0 (Convexity.StdSimplex.homeomorphI.symm t))) =
      H (t,1)
    simp [lowerTriangle_face_zero]
  have h4 : edge (H.comp lowerTriangleMap) 2 = slice H 0 := by
    ext t
    change H (lowerTriangleMap (simplexFace 1 2 (Convexity.StdSimplex.homeomorphI.symm t))) =
      H (0,t)
    simp [lowerTriangle_face_two]
  unfold δ
  rw [h0,h1,h2,h3,h4]
  abel

theorem Closed.square (hb : Closed b) (H : C(I × I, Y)) :
    b (slice H 1) - b (slice H 0) = b (track H 1) - b (track H 0) := by
  have h := Cochains.square b H
  rw [hb, hb, sub_self] at h
  exact sub_eq_zero.mp h.symm

theorem Closed.homotopic (hb : Closed b) {x y : Y} {p q : Path x y} (h : p.Homotopic q) :
    b p.toContinuousMap = b q.toContinuousMap := by
  obtain ⟨H⟩ := h
  let F := H.toHomotopy.toContinuousMap
  have h0 : slice F 0 = p.toContinuousMap := ContinuousMap.ext H.apply_zero
  have h1 : slice F 1 = q.toContinuousMap := ContinuousMap.ext H.apply_one
  have e0 : track F 0 = ContinuousMap.const I x := ContinuousMap.ext H.source
  have e1 : track F 1 = ContinuousMap.const I y := ContinuousMap.ext H.target
  have he := hb.square F
  rw [h0,h1,e0,e1,hb.const,hb.const,sub_self] at he
  exact (sub_eq_zero.mp he).symm

def asPath (p : C(I, X)) : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩

theorem Closed.exact [SimplyConnectedSpace Y] (hb : Closed b) : Exact b := by
  let y := Classical.arbitrary Y
  let P := PathConnectedSpace.somePath y
  refine ⟨fun x ↦ b (P x).toContinuousMap, fun p ↦ ?_⟩
  have h := hb.homotopic (SimplyConnectedSpace.paths_homotopic
    ((P (p 0)).trans (asPath p)) (P (p 1)))
  rw [hb.trans] at h
  exact eq_sub_of_add_eq' h

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.square
#print axioms S3xS3.Analysis.Cochains.Closed.exact
#print axioms S3xS3.Analysis.Cochains.Primitive.adjust
