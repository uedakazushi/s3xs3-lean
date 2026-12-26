module
public import StereoPatch
public import S3xS3.Statement

/-! The standard belt complement and its smooth filling after inverse surgery. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open NoExoticSixSphere.SphereRadialRetraction
open Metric Topology

namespace Surgery

abbrev Split := (Vector 4 × Vector 3) ≃L[ℝ] Vector 7
abbrev Tube := Vector 4 × Sphere 2
abbrev tubeModel := (𝓡 4).prod (𝓡 2)

def someSplit : Split :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin])).some

namespace Split
open Stereo
variable (L : Split)

abbrev tube : Tube → Sphere 6 := Radial.place (n := 2) L

def belt (s : Sphere 2) : Sphere 6 := L.tube (0,s)

def flip : (Vector 3 × Vector 4) ≃L[ℝ] Vector 7 :=
  (ContinuousLinearEquiv.prodComm ℝ (Vector 3) (Vector 4)).trans L

abbrev outside := Radial.region (n := 3) L.flip

theorem coord_zero (t : Sphere 2) : (Radial.coord L (L.belt t)).1 = 0 := by
  obtain ⟨a,_,ha⟩ := Radial.scaled L (0,t)
  change (Radial.coord L (Radial.place L (0,t))).1 = 0
  rw [ha]
  exact smul_zero a

theorem outside_eq : L.outside = (range L.belt)ᶜ := by
  ext p
  change (Radial.coord L p).1 ≠ 0 ↔ p ∉ range L.belt
  constructor
  · rintro h ⟨t,rfl⟩
    exact h (L.coord_zero t)
  · intro h he
    have hn : (Radial.coord L p).2 ≠ 0 := by
      intro h₂
      have hz : L.symm p.val = 0 := Prod.ext he h₂
      exact ne_zero_of_mem_unit_sphere p ((map_eq_zero_iff L.symm L.symm.injective).mp hz)
    have hr : Radial.read L p = (0,ray (Radial.coord L p).2) := by
      simp [Radial.read,he]
    apply h
    refine ⟨ray (Radial.coord L p).2,?_⟩
    rw [belt,tube,← hr]
    exact Radial.place_read L hn

theorem exchange (s : Sphere 3) {v : Vector 3} (hv : v ≠ 0) :
    L.tube (‖v‖ • s.val,ray v) = Radial.place L.flip ((‖v‖ ^ 2)⁻¹ • v,s) := by
  have h := norm_pos_iff.mpr hv
  change ray (L (‖v‖ • s.val,(ray v).val)) = ray (L (s.val,(‖v‖ ^ 2)⁻¹ • v))
  rw [ray_val hv,← ray_smul h (L (s.val,(‖v‖ ^ 2)⁻¹ • v)),← map_smul]
  have he : ‖v‖ * (‖v‖ ^ 2)⁻¹ = ‖v‖⁻¹ := by field_simp
  simp only [Prod.smul_mk,smul_smul,he]

def toProduct (p : Sphere 6) : SphereProduct :=
  ((Radial.read L.flip p).2,outer (Radial.read L.flip p).1)

def fromProduct (q : SphereProduct) : Sphere 6 :=
  Radial.place L.flip (project q.2,q.1)

theorem toProduct_ne (p : Sphere 6) : (L.toProduct p).2 ≠ pole := outer_ne _

theorem fromProduct_mem (q : SphereProduct) : L.fromProduct q ∈ L.outside :=
  Radial.mem _ _

theorem toProduct_smooth {p : Sphere 6} (hp : p ∈ L.outside) :
    ContMDiffAt (𝓡 6) S3xS3.P ∞ L.toProduct p := by
  have h := Radial.smooth_read L.flip hp
  exact h.snd.prodMk (outer_smooth.contMDiffAt.comp p h.fst)

theorem fromProduct_smooth {q : SphereProduct} (hq : q.2 ≠ pole) :
    ContMDiffAt S3xS3.P (𝓡 6) ∞ L.fromProduct q :=
  (Radial.smooth_place L.flip).contMDiffAt.comp q
    (((project_smooth hq).comp q contMDiffAt_snd).prodMk contMDiffAt_fst)

theorem to_from {q : SphereProduct} (hq : q.2 ≠ pole) :
    L.toProduct (L.fromProduct q) = q := by
  simp only [toProduct,fromProduct,Radial.read_place,outer_project hq,Prod.mk.eta]

theorem from_to {p : Sphere 6} (hp : p ∈ L.outside) :
    L.fromProduct (L.toProduct p) = p := by
  simp only [toProduct,fromProduct,project_outer,Prod.mk.eta,Radial.place_read L.flip hp]

theorem filling (s : Sphere 3) {v : Vector 3} (hv : v ≠ 0) :
    L.toProduct (L.tube (‖v‖ • s.val,ray v)) = (s,innerChart v) := by
  rw [L.exchange s hv]
  simp only [toProduct,Radial.read_place,inversion hv]

end Split
end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.Split.outside_eq
#print axioms S3xS3.Analysis.Surgery.Split.exchange
#print axioms S3xS3.Analysis.Surgery.Split.toProduct_smooth
#print axioms S3xS3.Analysis.Surgery.Split.fromProduct_smooth
#print axioms S3xS3.Analysis.Surgery.Split.to_from
#print axioms S3xS3.Analysis.Surgery.Split.from_to
#print axioms S3xS3.Analysis.Surgery.Split.filling
