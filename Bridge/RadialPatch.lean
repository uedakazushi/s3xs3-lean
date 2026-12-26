module
public import Wikipedia.NoExoticSixSphere.SphereRadialRetraction
public import Wikipedia.NoExoticSixSphere.GLOrthonormalization
public import Wikipedia.NoExoticSixSphere.SphereCompactificationChart
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Smooth split coordinates on a sphere using an arbitrary linear identification. -/
@[expose] public section
noncomputable section
namespace S3xS3.Analysis
open Function Set Filter ContinuousMap
open scoped Topology Manifold ContDiff
open NoExoticSixSphere NoExoticSixSphere.GLOrthonormalization
open NoExoticSixSphere.SphereRadialRetraction
open Metric Topology

namespace Surgery

scoped instance sphereRank (n : ℕ) :
    Fact (Module.finrank ℝ (Vector (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

def ray (x : Vector (n+1)) : Sphere n := retract (spherePole n) x

theorem ray_val {x : Vector (n+1)} (hx : x ≠ 0) :
    (ray x).val = ‖x‖⁻¹ • x := by
  simp only [ray,retract,dite_eq_right hx,NormedSpace.normalize]

@[simp] theorem ray_coe (x : Sphere n) : ray x.val = x := retract_coe _ x

theorem ray_smul {r : ℝ} (hr : 0 < r) (x : Vector (n+1)) : ray (r • x) = ray x := by
  by_cases h : x = 0
  · rw [h,smul_zero]
  apply Subtype.ext
  rw [ray_val (smul_ne_zero hr.ne' h),ray_val h]
  exact NormedSpace.normalize_smul_of_pos hr x

theorem ray_smooth {x : Vector (n+1)} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ ray x :=
  contMDiffAt_retract _ hx

namespace Radial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : (E × Vector (n+1)) ≃L[ℝ] Vector 7)

def place (q : E × Sphere n) : Sphere 6 := ray (L (q.1,q.2.val))

def coord (p : Sphere 6) : E × Vector (n+1) := L.symm p.val

def read (p : Sphere 6) : E × Sphere n :=
  (‖(coord L p).2‖⁻¹ • (coord L p).1,ray (coord L p).2)

def region : Set (Sphere 6) := {p | (coord L p).2 ≠ 0}

theorem nonzero (q : E × Sphere n) : L (q.1,q.2.val) ≠ 0 := by
  simpa only [map_ne_zero_iff L L.injective] using
    (show (q.1,q.2.val) ≠ (0 : E × Vector (n+1)) from
      fun h ↦ ne_zero_of_mem_unit_sphere q.2 (congrArg Prod.snd h))

theorem scaled (q : E × Sphere n) :
    ∃ a : ℝ, 0 < a ∧ coord L (place L q) = (a • q.1,a • q.2.val) := by
  refine ⟨‖L (q.1,q.2.val)‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr (nonzero L q)),?_⟩
  unfold coord place
  rw [ray_val (nonzero L q),map_smul,L.symm_apply_apply]
  rfl

theorem mem (q : E × Sphere n) : place L q ∈ region L := by
  obtain ⟨a,ha,h⟩ := scaled L q
  change (coord L (place L q)).2 ≠ 0
  rw [h]
  exact smul_ne_zero ha.ne' (ne_zero_of_mem_unit_sphere q.2)

theorem read_place (q : E × Sphere n) : read L (place L q) = q := by
  obtain ⟨a,ha,h⟩ := scaled L q
  simp only [read,h,norm_smul,Real.norm_eq_abs,abs_of_pos ha,norm_eq_of_mem_sphere q.2,
    mul_one,inv_smul_smul₀ ha.ne',ray_smul ha,ray_coe,Prod.mk.eta]

theorem place_read {p : Sphere 6} (hp : p ∈ region L) : place L (read L p) = p := by
  have hn : (coord L p).2 ≠ 0 := hp
  simp only [place,read,ray_val hn]
  change ray (L (‖(coord L p).2‖⁻¹ • coord L p)) = p
  rw [map_smul,ray_smul (inv_pos.mpr (norm_pos_iff.mpr hn))]
  unfold coord
  rw [L.apply_symm_apply,ray_coe]

theorem smooth_place :
    ContMDiff ((𝓘(ℝ,E)).prod (𝓡 n)) (𝓡 6) ∞ (place L) := by
  have h : ContMDiff ((𝓘(ℝ,E)).prod (𝓡 n)) (𝓡 7) ∞
      (fun q : E × Sphere n ↦ L (q.1,q.2.val)) :=
    L.contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))
  exact fun p ↦ (ray_smooth (nonzero L p)).comp p (h p)

theorem smooth_coord : ContMDiff (𝓡 6) 𝓘(ℝ,E × Vector (n+1)) ∞ (coord L) :=
  L.symm.contDiff.contMDiff.comp contMDiff_coe_sphere

theorem smooth_read {p : Sphere 6} (hp : p ∈ region L) :
    ContMDiffAt (𝓡 6) ((𝓘(ℝ,E)).prod (𝓡 n)) ∞ (read L) p := by
  have hn : (coord L p).2 ≠ 0 := hp
  have hx : ContMDiffAt (𝓡 6) 𝓘(ℝ,E) ∞ (fun q ↦ (coord L q).1) p :=
    (contDiff_fst.contMDiff.comp (smooth_coord L)) p
  have hy : ContMDiffAt (𝓡 6) (𝓡 (n+1)) ∞ (fun q ↦ (coord L q).2) p :=
    (contDiff_snd.contMDiff.comp (smooth_coord L)) p
  have h : ContDiffAt ℝ ∞ (fun y : Vector (n+1) ↦ ‖y‖⁻¹) (coord L p).2 :=
    (contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
  exact ((h.contMDiffAt.comp p hy).smul hx).prodMk ((ray_smooth hn).comp p hy)

theorem region_open : IsOpen (region L) :=
  isOpen_ne_fun (smooth_coord L).continuous.snd continuous_const

def patch : PartialDiffeomorph ((𝓘(ℝ,E)).prod (𝓡 n)) (𝓡 6) (E × Sphere n) (Sphere 6) ∞ where
  toFun := place L
  invFun := read L
  source := univ
  target := region L
  map_source' := fun q _ ↦ mem L q
  map_target' := fun _ _ ↦ mem_univ _
  left_inv' := fun q _ ↦ read_place L q
  right_inv' := fun _ hp ↦ place_read L hp
  open_source := isOpen_univ
  open_target := region_open L
  contMDiffOn_toFun := (smooth_place L).contMDiffOn
  contMDiffOn_invFun := fun _ hp ↦ (smooth_read L hp).contMDiffWithinAt

end Radial
end Surgery

end S3xS3.Analysis
#print axioms S3xS3.Analysis.Surgery.ray_smooth
#print axioms S3xS3.Analysis.Surgery.Radial.read_place
#print axioms S3xS3.Analysis.Surgery.Radial.place_read
#print axioms S3xS3.Analysis.Surgery.Radial.patch
