import Mathlib.Algebra.Module.Hom
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Data.Int.Cast.Lemmas

/-! # Integral polynomials in compatible operators on abelian groups -/

namespace OggCES
open Polynomial

/-- An additive map intertwining two operators commutes with evaluating every
integral polynomial in them, even if the scalar rings on the two sides differ. -/
theorem map_aeval_smul_of_intertwines {A B M N : Type*} [Ring A] [Ring B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (f : M →+ N) (s : A) (t : B) (comm : ∀ x, f (s • x) = t • f x)
    (P : ℤ[X]) (x : M) : f (aeval s P • x) = aeval t P • f x := by
  have powers (n : ℕ) : f (s^n • x) = t^n • f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' s, pow_succ' t, mul_smul, mul_smul, comm, ih]
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [map_add, add_smul, hp, hq]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, mul_smul,
      algebraMap_int_eq, Int.coe_castRingHom, Int.cast_smul_eq_zsmul, map_zsmul, powers]

/-- Evaluation on an integral eigenvector is valid for groups with torsion. -/
theorem aeval_smul_of_integer_eigenvalue {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (t : A) (x : M) (c : ℤ) (eigen : t • x = c • x) (P : ℤ[X]) :
    aeval t P • x = P.eval c • x := by
  let f := zmultiplesHom M x
  have comm (n : ℤ) : f (c • n) = t • f n := by
    change (c*n) • x = t • (n • x)
    rw [smul_comm t n, eigen, mul_comm, mul_smul]
  have result := map_aeval_smul_of_intertwines f c t comm P (1 : ℤ)
  simpa [f, coe_aeval_eq_eval] using result.symm

end OggCES
