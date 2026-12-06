module

public import OggCES.LaurentEquationDescent
public import OggCES.LaurentBranchField

/-! Descent of arbitrary bivariate equations between arithmetic Fourier
series. A linear functional normalizes a chosen nonzero coefficient,
including in an equation whose leading coefficient depends on j. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.LaurentEquation
open Polynomial HahnSeries LaurentDescent
open scoped Polynomial

variable {K L : Type*} [Field K] [Field L]

private def projectPoly {R S : Type*} [CommRing R] [CommRing S] (D : R →+ S) :
    R[X] →+ S[X] where
  toFun P := ⟨P.coeff.mapRange D D.map_zero⟩
  map_zero' := by ext n; change D ((0:R[X]).coeff n) = _; simp
  map_add' P Q := by ext n; change D ((P+Q).coeff n) = _; rw [Polynomial.coeff_add,map_add]; rfl

private theorem projected_coeff {R S : Type*} [CommRing R] [CommRing S] (D : R →+ S) (P : R[X]) (n : ℕ) :
    (projectPoly D P).coeff n = D (P.coeff n) := rfl

private theorem project_monomial {R S : Type*} [CommRing R] [CommRing S] (D : R →+ S) (n : ℕ) (a : R) :
    projectPoly D (monomial n a) = monomial n (D a) := by
  ext i
  by_cases h : n = i <;> simp [projected_coeff,coeff_monomial,h]

private theorem retract_polynomial [Algebra K L] (D : L →ₗ[K] K)
    {R S : Type*} [CommRing R] [CommRing S] (d : R →+ S)
    (v : R →+* LaurentSeries L) (w : S →+* LaurentSeries K)
    (coeff : ∀ a, retract D (v a) = w (d a)) (x : LaurentSeries K) (P : R[X]) :
    retract D (P.eval₂ v (change (algebraMap K L) x)) = (projectPoly d P).eval₂ w x := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [eval₂_add,map_add,h,k,map_add,eval₂_add]
  | monomial n a => rw [project_monomial,eval₂_monomial,eval₂_monomial,← map_pow,retract_mul,coeff]

theorem descend_nonmonic (ι : K →+* L) (x y : LaurentSeries K) (P : L[X][X])
    (i j : ℕ) (nonzero : (P.coeff i).coeff j ≠ 0)
    (vanishes : eval₂vars (change ι x) (change ι y) P = 0) :
    ∃ Q : K[X][X], (Q.coeff i).coeff j = 1 ∧ eval₂vars x y Q = 0 := by
  let _ := ι.toAlgebra
  obtain ⟨D,fix⟩ := Module.Projective.exists_dual_eq_one K nonzero
  refine ⟨projectPoly (projectPoly D.toAddMonoidHom) P,fix,?_⟩
  have coeff := retract_polynomial D D.toAddMonoidHom HahnSeries.C HahnSeries.C (retract_C D) x
  have e := retract_polynomial D (projectPoly D.toAddMonoidHom)
    (eval₂RingHom HahnSeries.C (change (algebraMap K L) x)) (eval₂RingHom HahnSeries.C x) coeff y P
  exact e.symm.trans ((congrArg (retract D) vanishes).trans (map_zero _))

end OggCES.J0.LaurentEquation
