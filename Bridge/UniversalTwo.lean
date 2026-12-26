module
public import EdgeCochain
public import SphereSixComplex.Prerequisites.Topology.Sphere.PositiveHomology
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! The universal two-cochain with values in integral two-chains modulo boundaries. -/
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

open CategoryTheory AlgebraicTopology

/-- Local solvability on every contractible parameter space. -/
def Solvable (ω : Two Y G) : Prop := ∀ (X : Type) [TopologicalSpace X]
  [ContractibleSpace X] (f : C(X, Y)), ∃ b, Primitive ω f b

abbrev Coeff (X : Type) [TopologicalSpace X] := ↥((integralChains X).opcycles 2)

def project (X : Type) [TopologicalSpace X] : chains X 2 →+ Coeff X :=
  ((integralChains X).pOpcycles 2).hom

def universal (X : Type) [TopologicalSpace X] : Two X (Coeff X) :=
  fun σ ↦ project X (simplexChain X 2 σ)

section
variable [ContractibleSpace X]

private theorem fill (n : ℕ) (c : chains X (n+1))
    (hc : ((integralChains X).d (n+1) n).hom c = 0) :
    ∃ b : chains X (n+2), ((integralChains X).d (n+2) (n+1)).hom b = c := by
  let K := integralChains X
  let _ : Subsingleton (K.homology (n+1)) :=
    subsingleton_integralSingularHomology_of_contractible _ (Nat.succ_ne_zero _)
  have h := (K.exactAt_iff_isZero_homology (n+1)).mpr
    (AddCommGrpCat.isZero_of_subsingleton _)
  rw [K.exactAt_iff' (n+2) _ n (by simp) (by simp), ShortComplex.ab_exact_iff] at h
  exact h c hc

theorem project_eq_of_boundary_eq (u v : chains X 2)
    (h : boundaryTwo X u = boundaryTwo X v) : project X u = project X v := by
  have hc : boundaryTwo X (u - v) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨a,ha⟩ := fill 1 (u-v) hc
  apply sub_eq_zero.mp
  rw [← map_sub, ← ha]
  exact ConcreteCategory.congr_hom ((integralChains X).d_pOpcycles 3 2) a

private theorem fillEdge {o : X} (r : ∀ x : X, Path o x) (p : C(I, X)) :
    ∃ c, boundaryTwo X c =
      pathChain (asPath p) - (pathChain (r (p 1)) - pathChain (r (p 0))) := by
  apply fill 0
  change boundaryOne X _ = _
  rw [map_sub, map_sub, boundaryOne_pathChain, boundaryOne_pathChain, boundaryOne_pathChain]
  abel

theorem self_primitive (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    ∃ b, Primitive (universal X) (.id X) b := by
  let r := PathConnectedSpace.somePath (Classical.arbitrary X)
  choose F hF using fillEdge r
  refine ⟨fun p ↦ project X (F p), fun σ ↦ ?_⟩
  change project X (F (edge σ 0)) - project X (F (edge σ 1)) + project X (F (edge σ 2)) =
    project X (simplexChain X 2 σ)
  rw [← map_sub, ← map_add]
  apply project_eq_of_boundary_eq
  have he (i : Fin 3) : pathChain (asPath (edge σ i)) =
      simplexChain X 1 (σ.comp (simplexFace 1 i)) :=
    congrArg (simplexChain X 1) (pathSimplex_simplexPath (σ.comp (simplexFace 1 i)))
  rw [map_add, map_sub, hF, hF, hF, he, he, he, boundaryTwo_simplex]
  have h₀ : edge σ 0 0 = edge σ 2 1 := (triangleEdge12 σ).source.trans (triangleEdge01 σ).target.symm
  have h₁ : edge σ 0 1 = edge σ 1 1 := (triangleEdge12 σ).target.trans (triangleEdge02 σ).target.symm
  have h₂ : edge σ 1 0 = edge σ 2 0 := (triangleEdge02 σ).source.trans (triangleEdge01 σ).source.symm
  rw [h₀, h₁, h₂]
  abel

end

def chainMap (f : C(X, Y)) : integralChains X ⟶ integralChains Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ)

theorem chainMap_simplex (f : C(X, Y)) (n : ℕ) (σ : C(simplex n, X)) :
    ((chainMap f).f n).hom (simplexChain X n σ) = simplexChain Y n (f.comp σ) := by
  exact ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
      (AddCommGrpCat.of ℤ) (simplexIndex X n σ)) 1

theorem universal_solvable (Y : Type) [TopologicalSpace Y] : Solvable (universal Y) := by
  intro X _ _ f
  obtain ⟨b,hb⟩ := self_primitive X
  let g : Coeff X →+ Coeff Y := (HomologicalComplex.opcyclesMap (chainMap f) 2).hom
  refine ⟨fun p ↦ g (b p), fun σ ↦ ?_⟩
  change g (b (edge σ 0)) - g (b (edge σ 1)) + g (b (edge σ 2)) = _
  rw [← map_sub, ← map_add]
  change g (δ b σ) = project Y (simplexChain Y 2 (f.comp σ))
  rw [hb, ← chainMap_simplex]
  exact ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap (chainMap f) 2)
    (simplexChain X 2 σ)

end Cochains

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Cochains.universal_solvable
#print axioms S3xS3.Analysis.Cochains.project_eq_of_boundary_eq
