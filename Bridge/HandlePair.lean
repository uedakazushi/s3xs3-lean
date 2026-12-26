module
public import Wikipedia.HopfProblem.DegreeCollapseSurgeryPairConnectivity
public import Wikipedia.HopfProblem.SphereHomologyVanishing
public import Wikipedia.HopfProblem.SphereHomologyTop
public import Wikipedia.NoExoticSixSphere.Topology.SimplyConnectedSphere
public import Wikipedia.NoExoticSixSphere.Definitions
public import Wikipedia.NoExoticSixSphere.GLOrthonormalization

/-! A primitive three-sphere attachment and the two exact sequences for the common handle body. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open Wikipedia.SmoothSixDPoincare
open Metric Topology
open Wikipedia.HopfProblem Wikipedia.HopfProblem.SingularMayerVietoris
open Wikipedia.HopfProblem.SphereHomology
open Wikipedia.HopfProblem.DegreeCollapse.SurgeryPairBody

namespace Surgery
variable {R X Y : Type} [TopologicalSpace R] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
  (D : SurgeryBoundaryPair (Vector 4) (Vector 3) R X Y)

local instance : SimplyConnectedSpace (Sphere 2) := EuclideanSphere.simplyConnectedSpace 0
local instance : SimplyConnectedSpace (Sphere 3) := EuclideanSphere.simplyConnectedSpace 1
local instance : Subsingleton (SingularHomology (Sphere 3) 1) :=
  unitSphere_homology_subsingleton 2 1 (by decide) (by decide)
local instance : Subsingleton (SingularHomology (Sphere 3) 2) :=
  unitSphere_homology_subsingleton 2 2 (by decide) (by decide)
local instance : Subsingleton (SingularHomology (Sphere 2) 3) :=
  unitSphere_homology_subsingleton 1 3 (by decide) (by decide)
local instance : Subsingleton (SingularHomology (Sphere 2) 4) :=
  unitSphere_homology_subsingleton 1 4 (by decide) (by decide)

include D in
theorem simply [SimplyConnectedSpace X] : SimplyConnectedSpace Y :=
  (Wikipedia.HopfProblem.DegreeCollapse.SurgeryPairBody.simplyConnected_iff D).mpr inferInstance

/-- A single attaching sphere mapping onto the first integral coordinate. -/
def Primitive {X : Type} [TopologicalSpace X] (f : C(Sphere 3,X)) : Prop :=
  ∃ (e : SingularHomology X 3 ≃ₗ[ℤ] (Fin 2 → ℤ)) (c : SingularHomology (Sphere 3) 3),
    e (singularHomologyMap f 3 c) = ![1,0]

private theorem cyclic_injective {G : Type} [AddCommGroup G] [Module ℤ G]
    (g : G) (hg : ∀ x, ∃ k : ℤ, k • g = x) (p : G →ₗ[ℤ] ℤ) (hp : p ≠ 0) :
    Injective p := by
  have he : p g ≠ 0 := by
    intro h
    apply hp
    ext x
    obtain ⟨k,rfl⟩ := hg x
    rw [map_zsmul,h,smul_zero,LinearMap.zero_apply]
  intro x y h
  obtain ⟨k,rfl⟩ := hg x
  obtain ⟨m,rfl⟩ := hg y
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at h
  rw [mul_right_cancel₀ he h]

theorem Primitive.injective {X : Type} [TopologicalSpace X] {f : C(Sphere 3,X)}
    (h : Primitive f) : Injective (singularHomologyMap f 3) := by
  obtain ⟨e,c,hc⟩ := h
  let p := (LinearMap.proj (0 : Fin 2)).comp (e.toLinearMap.comp (singularHomologyMap f 3))
  have hp : p ≠ 0 := by
    intro he
    have h : p c = 1 := congrFun hc 0
    rw [he,LinearMap.zero_apply] at h
    contradiction
  exact fun _ _ hxy ↦ cyclic_injective _ (unitSphereTopClass_generates 2) p hp
    (congrArg (fun y ↦ e y 0) hxy)

omit [CompactSpace Y] in
theorem bodyTwo [Subsingleton (SingularHomology X 2)] :
    Subsingleton (SingularHomology (Space D) 2) :=
  ((oldHandleData D).old_surjective 1).subsingleton

theorem bodyThree (hp : Primitive D.attachingSphere) :
    ∃ g : SingularHomology (Space D) 3, ∀ x, ∃ k : ℤ, k • g = x := by
  obtain ⟨e,c,hc⟩ := hp
  let a := singularHomologyMap D.attachingSphere 3 c
  let b := e.symm ![0,1]
  let f := singularHomologyMap (oldMap D) 3
  have ha : f a = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← exact_at_old D 3 (by decide)]
    exact ⟨c,rfl⟩
  refine ⟨f b,fun x ↦ ?_⟩
  have hs : Surjective f := (oldHandleData D).old_surjective 2
  obtain ⟨y,rfl⟩ := hs x
  have hy : e y 0 • a + e y 1 • b = y := by
    apply e.injective
    have h₀ : e a = ![1,0] := hc
    have h₁ : e b = ![0,1] := e.apply_symm_apply _
    rw [map_add,map_zsmul,map_zsmul,h₀,h₁]
    funext i
    fin_cases i <;> simp
  have h := congrArg f hy
  rw [map_add,map_zsmul,map_zsmul,ha,zsmul_zero,zero_add] at h
  exact ⟨e y 1,h⟩

theorem bodyFour [Subsingleton (SingularHomology X 4)] (hp : Primitive D.attachingSphere) :
    Subsingleton (SingularHomology (Space D) 4) := by
  have hz (x) : oldConnecting D 3 x = 0 := by
    have h : oldConnecting D 3 x ∈ LinearMap.ker (singularHomologyMap D.attachingSphere 3) := by
      rw [← exact_at_attaching D 3 (by decide)]
      exact ⟨x,rfl⟩
    rwa [LinearMap.ker_eq_bot.mpr hp.injective,Submodule.mem_bot] at h
  suffices Surjective (singularHomologyMap (oldMap D) 4) from this.subsingleton
  intro x
  have h := LinearMap.mem_ker.mpr (hz x)
  rw [← exact_at_body_old] at h
  exact h

theorem newFour [Subsingleton (SingularHomology X 4)] (hp : Primitive D.attachingSphere) :
    Subsingleton (SingularHomology Y 4) := by
  let _ := bodyFour D hp
  exact ((newHandleData D).old_injective 4 (by decide)).subsingleton


theorem newThree [Subsingleton (SingularHomology X 2)] (hp : Primitive D.attachingSphere)
    (hd : ¬ Nonempty (SingularHomology Y 2 ≃ₗ[ℤ] ℤ)) :
    Subsingleton (SingularHomology Y 3) := by
  let _ := bodyTwo D
  let e := unitSphereHomologyTopEquiv 1
  let p := newConnecting D 2
  have hn : e.toLinearMap.comp p ≠ 0 := by
    intro h
    have hz : newConnecting D 2 = 0 := by
      ext x
      apply e.injective
      exact (LinearMap.congr_fun h x).trans (by simp)
    let f := singularHomologyMap D.beltSphere 2
    have hi : Injective f := by
      apply LinearMap.ker_eq_bot.mp
      rw [← exact_at_belt D 2 (by decide),hz,LinearMap.range_zero]
    have hs : Surjective f := by
      intro x
      change x ∈ LinearMap.range f
      rw [exact_at_new D 2 (by decide)]
      exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    exact hd ⟨(LinearEquiv.ofBijective f ⟨hi,hs⟩).symm.trans e⟩
  obtain ⟨g,hg⟩ := bodyThree D hp
  have hi := cyclic_injective g hg _ hn
  have hz (x : SingularHomology Y 3) : singularHomologyMap (newMap D) 3 x = 0 := by
    have h : singularHomologyMap (newMap D) 3 x ∈ LinearMap.ker p := by
      rw [← exact_at_body_new D 2]
      exact ⟨x,rfl⟩
    apply hi
    rw [LinearMap.comp_apply,LinearMap.mem_ker.mp h,map_zero,map_zero]
  exact ⟨fun x y ↦ (newHandleData D).old_injective 3 (by decide)
    ((hz x).trans (hz y).symm)⟩

end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.simply
#print axioms S3xS3.Analysis.Surgery.Primitive.injective
#print axioms S3xS3.Analysis.Surgery.bodyTwo
#print axioms S3xS3.Analysis.Surgery.bodyThree
#print axioms S3xS3.Analysis.Surgery.bodyFour
#print axioms S3xS3.Analysis.Surgery.newFour
#print axioms S3xS3.Analysis.Surgery.newThree
