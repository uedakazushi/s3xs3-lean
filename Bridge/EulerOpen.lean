module
public import SphereSixComplex.Prerequisites.Topology.MayerVietoris.DegreeZero
public import SphereSixComplex.Prerequisites.Topology.MayerVietoris.EulerCharacteristic
public import SphereSixComplex.Prerequisites.Topology.MayerVietoris.IntegralSequence
public import SphereSixComplex.Prerequisites.Topology.Torus.FourTorusHomology
public import SphereSixComplex.Prerequisites.Topology.Sphere.SmoothRecognition

/-! Mayer–Vietoris on open subsets with a common six-dimensional homology bound. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open SphereSixComplex SphereSixComplex.StandardTorusHomology
open Set Filter ContinuousMap
open scoped Topology ContinuousMap

/-- The Euler characteristic together with the finiteness justifying it. -/
structure Euler (X : Type) [TopologicalSpace X] (n : ℤ) : Prop where
  finite : IntegralHomologyFiniteSix X
  eq : integralHomologyEulerCharacteristicSix X = n

class OpenBound (X : Type) [TopologicalSpace X] : Prop where
  high : ∀ V : Set X, IsOpen V → ∀ k, 6 < k → Subsingleton (IntegralSingularHomology k V)

namespace Euler

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {a b c : ℤ}

theorem congr (h : Euler X a) (he : a = b) : Euler X b := he ▸ h

theorem homeo (h : Euler X a) (e : X ≃ₜ Y) : Euler Y a :=
  ⟨h.finite.homeomorph e,(integralHomologyEulerCharacteristicSix_homeomorph e).symm.trans h.eq⟩

theorem homotopy (h : Euler X a) (e : X ≃ₕ Y) : Euler Y a := by
  let f (k) := integralSingularHomologyEquivOfHomotopyEquiv k e
  refine ⟨⟨fun k ↦ ?_,fun k hk ↦ ?_⟩,?_⟩
  · let _ := h.finite.finite_homology k
    exact Module.Finite.equiv (f k).toIntLinearEquiv
  · let _ := h.finite.subsingleton_homology_of_six_lt k hk
    exact (f k).symm.injective.subsingleton
  · rw [← h.eq]
    unfold integralHomologyEulerCharacteristicSix
    have hr (k) := (f k).toIntLinearEquiv.finrank_eq
    rw [hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6]

theorem prod_left (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] (h : Euler X a) :
    Euler (Y × X) a := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  exact h.homotopy (((e.prodCongr (.refl X)).trans
    (Homeomorph.uniqueProd Unit X).toHomotopyEquiv).symm)

theorem prod_right (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] (h : Euler X a) :
    Euler (X × Y) a := (h.prod_left Y).homeo (Homeomorph.prodComm _ _)

theorem empty (X : Type) [TopologicalSpace X] [IsEmpty X] : Euler X 0 := by
  have h := subsingleton_integralSingularHomology_of_isEmpty X
  refine ⟨⟨fun k ↦ by let _ := h k; infer_instance,fun k _ ↦ h k⟩,?_⟩
  have hr (k) : Module.finrank ℤ (IntegralSingularHomology k X) = 0 := by
    let _ := h k
    exact Module.finrank_eq_zero_of_subsingleton _ _
  simp [integralHomologyEulerCharacteristicSix,hr]

theorem torus (n : ℕ) (hn : n ≤ 6) :
    Euler (StdTorus n) (if n = 0 then 1 else 0) := by
  refine ⟨⟨finite_homology_stdTorus n,fun k hk ↦ subsingleton_homology_stdTorus_of_lt n k
    (hn.trans_lt hk)⟩,?_⟩
  have hr (k) := (stdTorusHomology n k).toIntLinearEquiv.finrank_eq
  unfold integralHomologyEulerCharacteristicSix
  rw [hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6]
  interval_cases n <;> norm_num [Nat.choose]

theorem contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] : Euler X 1 := by
  let _ : ContractibleSpace (StdTorus 0) := inferInstance
  exact (torus 0 (by decide)).homotopy (ContractibleSpace.hequiv _ _).some

theorem union [OpenBound X] {V W : Set X} (hv : IsOpen V) (hw : IsOpen W)
    (h : Euler V a) (k : Euler W b) (l : Euler (V ∩ W : Set X) c) :
    Euler (V ∪ W : Set X) (a+b-c) := by
  obtain ⟨hf,he⟩ := integralMayerVietorisEulerAdditivitySeven_of_finiteSix V W
    h.finite k.finite l.finite
    (AlgebraicTopology.BinaryOpenCover.integralMayerVietorisExactSequence_of_isOpen V W hv hw)
    (IntegralMayerVietoris.sumMap_zero_surjective V W hv hw)
  have hs : IntegralHomologyFiniteSix (V ∪ W : Set X) :=
    ⟨hf.finite_homology,OpenBound.high _ (hv.union hw)⟩
  rw [integralHomologyEulerCharacteristicSeven_eq_six_of_finiteSix hs,h.eq,k.eq,l.eq] at he
  exact ⟨hs,he⟩

theorem union_zero [OpenBound X] {V W : Set X} (hv : IsOpen V) (hw : IsOpen W)
    (h : Euler V 0) (k : Euler W 0) (l : Euler (V ∩ W : Set X) 0) :
    Euler (V ∪ W : Set X) 0 := (union hv hw h k l).congr (by norm_num)

end Euler

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Euler.homotopy
#print axioms S3xS3.Analysis.Euler.contractible
#print axioms S3xS3.Analysis.Euler.torus
#print axioms S3xS3.Analysis.Euler.union
#print axioms S3xS3.Analysis.Euler.union_zero
