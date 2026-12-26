module

public import S3xS3.Decagon.Torus
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The varying period quotient on a marked chart

The idea of using continuity of inversion on linear equivalences follows
`SphereSixComplex/TorusFamily/RealPeriodTrivialization.lean` (deancureton/sphere-six-complex,
b783b990d46c5f5ce02a4ecbbb2c02408b452cde). Here the base is an arbitrary topological
space, and the period matrix is the triangular extension from the decagon.
-/

@[expose] public section

namespace S3xS3.Decagon.Period

/-- Marked data on one chart of the smooth locus. -/
structure Family (U : Type*) [TopologicalSpace U] where
  t : U → ℂ
  τ : U → ℂ
  σ : U → ℂ
  ct : Continuous t
  cτ : Continuous τ
  cσ : Continuous σ
  ht : ∀ u, (t u).im ≠ 0
  hτ : ∀ u, (τ u).im ≠ 0

namespace Family

noncomputable section

variable {U : Type*} [TopologicalSpace U] (F : Family U)

def frame (u : U) : (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ :=
  periodEquiv (F.ht u) (F.hτ u) (F.σ u)

theorem continuous_frame :
    Continuous (fun u => (F.frame u : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ)) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun u => period (F.t u) (F.τ u) (F.σ u) (v 0) (v 1) (v 2) (v 3))
  exact (continuous_const.add (continuous_const.mul F.cτ)).prodMk
    ((continuous_const.sub (F.ct.mul continuous_const)).add (continuous_const.mul F.cσ))

theorem continuous_coordinates :
    Continuous (fun u => ((F.frame u).symm : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ))) := by
  simp_rw [← ContinuousLinearMap.inverse_equiv]
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (contDiffAt_map_inverse (n := 0) (F.frame u)).continuousAt.comp
    (f := fun v => (F.frame v : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ)) F.continuous_frame.continuousAt

/-- Both directions are jointly continuous in the parameter and the fibre. -/
def coverEquiv : (U × (Fin 4 → ℝ)) ≃ₜ (U × (ℂ × ℂ)) where
  toFun p := (p.1,F.frame p.1 p.2)
  invFun p := (p.1,(F.frame p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun :=
    continuous_fst.prodMk ((F.continuous_frame.comp continuous_fst).clm_apply continuous_snd)
  continuous_invFun :=
    continuous_fst.prodMk ((F.continuous_coordinates.comp continuous_fst).clm_apply continuous_snd)

/-- First invert the frame and then reduce its four coordinates modulo one. -/
def project : U × (ℂ × ℂ) → U × UnitAddTorus (Fin 4) :=
  Prod.map id modOne ∘ F.coverEquiv.symm

theorem open_quotient : IsOpenQuotientMap F.project :=
  (IsOpenQuotientMap.id.prodMap modOne_quotient).comp F.coverEquiv.symm.isOpenQuotientMap

theorem marked_project (u : U) (z : ℂ × ℂ) :
    fibreHomeomorph (F.ht u) (F.hτ u) (F.σ u) (F.project (u,z)).2 =
    QuotientAddGroup.mk z := by
  change fibreHomeomorph _ _ _ (modOne ((F.frame u).symm z)) = _
  rw [fibreHomeomorph_apply]
  exact congrArg QuotientAddGroup.mk ((F.frame u).apply_symm_apply z)

/-- The fibres of `project` are exactly the translations by the moving lattice.
This identifies the quotient relation independently of the marked coordinates. -/
theorem project_eq (p q : U × (ℂ × ℂ)) :
    F.project p = F.project q ↔
      p.1 = q.1 ∧ -p.2 + q.2 ∈ lattice (F.t p.1) (F.τ p.1) (F.σ p.1) := by
  obtain ⟨u,z⟩ := p
  obtain ⟨v,w⟩ := q
  rw [Prod.ext_iff]
  apply and_congr_right
  intro he
  change u = v at he
  subst v
  rw [← (fibreHomeomorph (F.ht u) (F.hτ u) (F.σ u)).injective.eq_iff,
    marked_project, marked_project, QuotientAddGroup.eq]

/-- Quotient topology of the total space over the marked chart. -/
abbrev Total := Quotient (Setoid.ker F.project)

def trivialization : F.Total ≃ₜ U × UnitAddTorus (Fin 4) :=
  Topology.IsQuotientMap.homeomorph (f := ⟨F.project,F.open_quotient.continuous⟩)
    F.open_quotient.isQuotientMap

theorem trivialization_mk (p : U × (ℂ × ℂ)) :
    F.trivialization (Quotient.mk _ p) = F.project p := rfl

/-- Projection to the base is proper, even on a noncompact marked chart. -/
theorem proper_projection : IsProperMap (Prod.fst ∘ F.trivialization) :=
  isProperMap_fst_of_compactSpace.comp F.trivialization.isProperMap

variable {V : Type*} [TopologicalSpace V] (G : Family V)

/-- A transition between marked charts. A freely chosen translation includes
the change of origin needed when regluing around a smooth value. -/
structure Overlap where
  base : U ≃ₜ V
  linear : U → (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)
  offset : U → ℂ × ℂ
  clin : Continuous (fun u => (linear u : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
  coff : Continuous offset
  maps : ∀ u, linear u '' (lattice (F.t u) (F.τ u) (F.σ u) : Set (ℂ × ℂ)) =
    (lattice (G.t (base u)) (G.τ (base u)) (G.σ (base u)) : Set (ℂ × ℂ))

namespace Overlap

variable {F G} (e : Overlap F G)

def lift : (U × (ℂ × ℂ)) ≃ₜ (V × (ℂ × ℂ)) where
  toFun p := (e.base p.1,e.linear p.1 p.2 + e.offset p.1)
  invFun p := (e.base.symm p.1,
    (e.linear (e.base.symm p.1)).symm (p.2 - e.offset (e.base.symm p.1)))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (e.base.continuous.comp continuous_fst).prodMk
    (((e.clin.comp continuous_fst).clm_apply continuous_snd).add (e.coff.comp continuous_fst))
  continuous_invFun := by
    have hi : Continuous fun u => ((e.linear u).symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
      simp_rw [← ContinuousLinearMap.inverse_equiv]
      apply continuous_iff_continuousAt.mpr
      intro u
      exact (contDiffAt_map_inverse (n := 0) (e.linear u)).continuousAt.comp
        (f := fun u => (e.linear u : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) e.clin.continuousAt
    have h := e.base.symm.continuous.comp
      (continuous_fst : Continuous (Prod.fst : V × (ℂ × ℂ) → V))
    exact h.prodMk ((hi.comp h).clm_apply (continuous_snd.sub (e.coff.comp h)))

theorem lift_apply (p : U × (ℂ × ℂ)) :
    e.lift p = (e.base p.1, e.linear p.1 p.2 + e.offset p.1) := rfl

theorem respects (p q : U × (ℂ × ℂ)) :
    (Setoid.ker F.project) p q ↔ (Setoid.ker G.project) (e.lift p) (e.lift q) := by
  obtain ⟨u,z⟩ := p
  obtain ⟨v,w⟩ := q
  simp only [Setoid.ker_def, project_eq, lift_apply, e.base.injective.eq_iff]
  apply and_congr_right
  intro h
  subst v
  change _ ↔ _ ∈ (lattice _ _ _ : Set (ℂ × ℂ))
  rw [← e.maps u, show -(e.linear u z + e.offset u) + (e.linear u w + e.offset u) =
    e.linear u (-z+w) by rw [map_add, map_neg]; abel]
  exact (e.linear u).injective.mem_set_image.symm

def transition : F.Total ≃ₜ G.Total where
  toEquiv := Quotient.congr e.lift.toEquiv e.respects
  continuous_toFun := e.lift.continuous.quotient_map' (fun _ _ h => (e.respects _ _).mp h)
  continuous_invFun := e.lift.symm.continuous.quotient_map' (fun p q h =>
    (e.respects _ _).mpr (by simpa using h))

theorem transition_mk (p : U × (ℂ × ℂ)) :
    e.transition (Quotient.mk _ p) = Quotient.mk _ (e.lift p) := rfl

/-- Turn the analytic transformation laws for marked parameters into a
continuous transition on the entire family. Translations are unrestricted. -/
def ofShear (F : Family U) (G : Family V) (g : U ≃ₜ V)
    {a b c d p q r s : ℤ} {A B : ℂ} {X Y X' Y' : U → ℂ}
    (hdet : a*d-b*c = 1) (hb : B ≠ 0) (hj : ∀ u, c*F.t u+d ≠ 0)
    (ht : ∀ u, G.t (g u) = (a*F.t u+b)/(c*F.t u+d))
    (hτ : ∀ u, F.τ u = -A/B) (hτ' : ∀ u, G.τ (g u) = -A/B)
    (hσ : ∀ u, F.σ u = -(X u-F.t u*Y u)/B)
    (hσ' : ∀ u, G.σ (g u) = -(X' u-G.t (g u)*Y' u)/B)
    (hx : ∀ u, X' u = a*X u+b*Y u+A*p+B*r)
    (hy : ∀ u, Y' u = c*X u+d*Y u+A*q+B*s)
    (v : U → ℂ × ℂ) (hv : Continuous v) : Overlap F G where
  base := g
  linear u := shearEquiv (hj u) (p-G.t (g u)*q)
  offset := v
  coff := hv
  clin := by
    apply continuous_clm_apply.mpr
    intro z
    change Continuous (fun u => (z.1,z.2/(c*F.t u+d)+(p-G.t (g u)*q)*z.1))
    exact continuous_const.prodMk
      ((continuous_const.div ((continuous_const.mul F.ct).add continuous_const) hj).add
        ((continuous_const.sub ((G.ct.comp g.continuous).mul continuous_const)).mul
          continuous_const))
  maps u := by
    rw [hτ u,hσ u,hτ' u,hσ' u]
    exact shear_lattice hdet (hj u) (ht u) hb (hx u) (hy u)

/-- To check a cocycle it suffices to compare lifts modulo periods. -/
theorem cocycle {W : Type*} [TopologicalSpace W] {H : Family W}
    (f : Overlap G H) (g : Overlap F H)
    (h : ∀ p, H.project (f.lift (e.lift p)) = H.project (g.lift p)) :
    e.transition.trans f.transition = g.transition := by
  apply Homeomorph.ext
  intro x
  induction x using Quotient.inductionOn with
  | h p =>
    rw [Homeomorph.trans_apply, transition_mk, transition_mk, transition_mk]
    exact Quotient.sound (h p)

end Overlap

end

end Family

end S3xS3.Decagon.Period
