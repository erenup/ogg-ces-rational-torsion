module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Affine coordinates on the two standard charts of the binary projective
spectrum, obtained by homogeneous localization and dehomogenization. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.BinaryProj

open AlgebraicGeometry HomogeneousLocalization Polynomial
open scoped Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type*) [CommRing k]

abbrev Gr := MvPolynomial.homogeneousSubmodule (Fin 2) k
abbrev P := MvPolynomial (Fin 2) k
abbrev variableAt (i : Fin 2) : P k := MvPolynomial.X i
theorem variable_deg (i : Fin 2) : variableAt k i ∈ Gr k 1 := MvPolynomial.isHomogeneous_X _ _

abbrev chart (i : Fin 2) := Away (Gr k) (variableAt k i)

def dehom (e : Equiv.Perm (Fin 2)) : P k →+* k[X] :=
  (MvPolynomial.aeval ![Polynomial.X,1]).toRingHom.comp (MvPolynomial.renameEquiv k e).toRingHom

theorem dehom_variable (e : Equiv.Perm (Fin 2)) (i : Fin 2) :
    dehom k e (variableAt k i) = ![Polynomial.X,1] (e i) := by
  simp [dehom, variableAt]

def dehomChart (e : Equiv.Perm (Fin 2)) : chart k (e.symm 1) →+* k[X] :=
  (Localization.awayLift (dehom k e) (variableAt k (e.symm 1))
    (by simp [dehom_variable])).comp (algebraMap _ _)

theorem dehomChart_mk (e : Equiv.Perm (Fin 2)) (n : ℕ) (p : P k)
    (h : p ∈ Gr k (n • 1)) :
    dehomChart k e (Away.mk (Gr k) (variable_deg k (e.symm 1)) n p h) = dehom k e p := by
  have u : dehom k e (variableAt k (e.symm 1)) * 1 = 1 := by simp [dehom_variable]
  change Localization.awayLift _ _ (isUnit_iff_exists_inv.mpr ⟨1,u⟩) (Localization.mk p _) = _
  rw [Localization.awayLift_mk (hv := u)]
  simp

theorem dehom_homogeneous_injective (e : Equiv.Perm (Fin 2)) (n : ℕ) {p q : P k}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n) (h : dehom k e p = dehom k e q) : p = q := by
  apply (MvPolynomial.renameEquiv k e).injective
  exact (Polynomial.homogenize_eq_of_isHomogeneous hp.rename_isHomogeneous rfl).symm.trans
    (Polynomial.homogenize_eq_of_isHomogeneous hq.rename_isHomogeneous h.symm)

theorem dehomChart_injective (e : Equiv.Perm (Fin 2)) : Function.Injective (dehomChart k e) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply eq_bot_iff.mpr
  intro u hu
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (Gr k) (variable_deg k (e.symm 1)) u
  change dehomChart k e _ = 0 at hu
  rw [dehomChart_mk] at hu
  have zero : p = 0 := dehom_homogeneous_injective k e _ hp (MvPolynomial.isHomogeneous_zero _ _ _)
    (hu.trans (map_zero _).symm)
  subst p
  apply val_injective (Submonoid.powers _)
  simp [Localization.mk_eq_mk']

theorem dehomChart_surjective (e : Equiv.Perm (Fin 2)) : Function.Surjective (dehomChart k e) := by
  intro p
  let q := p.homogenize p.natDegree
  let g := MvPolynomial.renameEquiv k e
  have dq : (g.symm q).IsHomogeneous (p.natDegree • 1) := by
    simpa [g,q,MvPolynomial.renameEquiv_symm] using ((p.isHomogeneous_homogenize (n := p.natDegree)).rename_isHomogeneous (f := e.symm))
  refine ⟨Away.mk (Gr k) (variable_deg k (e.symm 1)) _ _ dq, ?_⟩
  erw [dehomChart_mk]
  change MvPolynomial.aeval _ (g (g.symm q)) = p
  simp [q]

/-- On either standard chart the degree-zero localization is a polynomial
ring, with coordinate the other variable divided by the inverted one. -/
def polynomialChart (e : Equiv.Perm (Fin 2)) : chart k (e.symm 1) ≃+* k[X] :=
  RingEquiv.ofBijective _ ⟨dehomChart_injective k e,dehomChart_surjective k e⟩

end OggCES.J0.BinaryProj
