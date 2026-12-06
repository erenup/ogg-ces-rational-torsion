/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.PatternOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Translation norm of distinguished polynomial factors

The resultant acts on a monic polynomial by raising each root to the r-th
power. It gives a polynomial over the original coefficient ring and preserves
the Eisenstein coefficient bounds used by Weierstrass preparation.
-/

section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OggCES.J0.Weierstrass

open Polynomial
open scoped Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Monic polynomial whose roots, with multiplicity, are the r-th powers of
the roots of a given monic polynomial. The output variable is the coordinate X^r. -/
def powerRoots (r : ℕ) (P : R[X]) : R[X] :=
  (P.map C).resultant (C X - X^r) P.natDegree r

theorem map_powerRoots [Nontrivial S] (ι : R →+* S) (r : ℕ) (P : R[X]) (hP : P.Monic) :
    (powerRoots r P).map ι = powerRoots r (P.map ι) := by
  change Polynomial.mapRingHom ι _ = _
  rw [powerRoots, ← resultant_map_map, powerRoots, hP.natDegree_map]
  congr 1
  · rw [map_map, map_map, mapRingHom_comp_C]
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [coe_mapRingHom, Polynomial.map_X]

private theorem degree_relation_bound [Nontrivial R] (r : ℕ) :
    (C (X : R[X]) - X^r).natDegree ≤ r :=
  (natDegree_sub_le ..).trans (by simp)

theorem powerRoots_mul [IsDomain R] (r : ℕ) (P Q : R[X]) (hP : P.Monic) (hQ : Q.Monic) :
    powerRoots r (P*Q) = powerRoots r P * powerRoots r Q := by
  unfold powerRoots
  rw [Polynomial.map_mul, natDegree_mul hP.ne_zero hQ.ne_zero]
  simpa [hP.natDegree_map, hQ.natDegree_map] using
    resultant_mul_left (P.map C) (Q.map C) (C (X : R[X])-X^r) r (degree_relation_bound r)

@[simp] theorem powerRoots_one [Nontrivial R] (r : ℕ) : powerRoots r (1 : R[X]) = 1 := by
  rw [powerRoots, Polynomial.map_one, natDegree_one]
  exact (resultant_C_zero_left _ 1 r).trans (one_pow _)

@[simp] theorem powerRoots_linear [Nontrivial R] (r : ℕ) (a : R) :
    powerRoots r (X-C a) = X - C (a^r) := by
  rw [powerRoots, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ _ (degree_relation_bound r)]
  simp

private def rootPolynomial (s : Multiset R) (r : ℕ) : R[X] :=
  (s.map fun a ↦ X - C (a^r)).prod

@[simp] private theorem rootPolynomial_zero (r : ℕ) : rootPolynomial (0 : Multiset R) r = 1 := by
  simp [rootPolynomial]

@[simp] private theorem rootPolynomial_cons (a : R) (s : Multiset R) (r : ℕ) :
    rootPolynomial (a ::ₘ s) r = (X-C (a^r)) * rootPolynomial s r := by simp [rootPolynomial]

private theorem rootPolynomial_monic [Nontrivial R] (s : Multiset R) (r : ℕ) : (rootPolynomial s r).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [rootPolynomial_cons]; exact (monic_X_sub_C _).mul ih

private theorem rootPolynomial_degree [IsDomain R] (s : Multiset R) (r : ℕ) :
    (rootPolynomial s r).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [rootPolynomial_cons, natDegree_mul (X_sub_C_ne_zero _) (rootPolynomial_monic s r).ne_zero,
      natDegree_X_sub_C, ih, Multiset.card_cons, Nat.add_comm]

private theorem powerRoots_split [IsDomain R] (r : ℕ) (s : Multiset R) :
    powerRoots r (rootPolynomial s 1) = rootPolynomial s r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [powerRoots_mul r _ _ (monic_X_sub_C _) (rootPolynomial_monic s 1), ih]

private theorem powerRoots_over_closed {K : Type*} [Field K] [IsAlgClosed K]
    (r : ℕ) (P : K[X]) (hP : P.Monic) : powerRoots r P = rootPolynomial P.roots r := by
  have hp : P = rootPolynomial P.roots 1 := by
    simpa [rootPolynomial] using (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  exact (congrArg (powerRoots r) hp).trans (powerRoots_split r _)

/-- The operation preserves monicity and degree over every integral domain. -/
theorem monic_degree_powerRoots [IsDomain R] (r : ℕ) (P : R[X]) (hP : P.Monic) :
    (powerRoots r P).Monic ∧ (powerRoots r P).natDegree = P.natDegree := by
  let K := AlgebraicClosure (FractionRing R)
  let j := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have inj : Function.Injective j := (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  have eqn := (map_powerRoots j r P hP).trans (powerRoots_over_closed r _ (hP.map _))
  refine ⟨inj.monic_map_iff.mpr (eqn ▸ rootPolynomial_monic _ _), ?_⟩
  rw [← natDegree_map_eq_of_injective inj (powerRoots r P), eqn, rootPolynomial_degree,
    ← (IsAlgClosed.splits (P.map j)).natDegree_eq_card_roots, hP.natDegree_map]

theorem distinguished_powerRoots [IsDomain R] (I : Ideal R) (hI : I ≠ ⊤)
    (r : ℕ) (hr : 0 < r) (P : R[X]) (hP : P.IsDistinguishedAt I) :
    (powerRoots r P).IsDistinguishedAt I := by
  let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hpow (d : ℕ) : powerRoots r (X^d : (R ⧸ I)[X]) = X^d := by
    rw [powerRoots, Polynomial.map_pow, Polynomial.map_X, natDegree_X_pow,
      resultant_X_pow_left _ _ _ (degree_relation_bound r)]
    simp [coeff_X_pow, hr.ne]
  have eqn := map_powerRoots (Ideal.Quotient.mk I) r P hP.monic
  rw [hP.map_eq_X_pow, hpow] at eqn
  obtain ⟨hm,hd⟩ := monic_degree_powerRoots r P hP.monic
  refine ⟨⟨fun {n} hn ↦ ?_⟩, hm⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coeff_map, eqn, coeff_X_pow]
  simp [show n ≠ P.natDegree by omega]

@[simp] theorem rescale_constant (a b : R) : PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext i
  cases i <;> simp [PowerSeries.coeff_C]

section GeometricProduct

variable {K : Type*} [Field K] (r : ℕ) (hr : 0 < r) {ζ : K} (hz : IsPrimitiveRoot ζ r)

include hr hz

private theorem translated_linear (a : K) :
    EulerRoot.translatedProduct r ζ (PowerSeries.X - PowerSeries.C a) =
      ((-1 : PowerSeries K)^(r+1)) * (PowerSeries.X^r - PowerSeries.C (a^r)) := by
  have prim := hz.map_of_injective (PowerSeries.C_injective (R := K))
  have hprod := X_pow_sub_C_eq_prod prim hr (rfl : (PowerSeries.X : PowerSeries K)^r = _)
  have h := congrArg (Polynomial.eval (PowerSeries.C a)) hprod
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at h
  rw [EulerRoot.translatedProduct_apply]
  calc
    _ = ∏ j ∈ Finset.range r, -(PowerSeries.C a - PowerSeries.C ζ^j * PowerSeries.X) := by
      apply Finset.prod_congr rfl
      intro j _
      simp [PowerSeries.rescale_X, neg_sub]
    _ = _ := by
      rw [Finset.prod_neg, Finset.card_range, ← h, pow_succ, map_pow]
      ring

private theorem translated_roots (s : Multiset K) :
    EulerRoot.translatedProduct r ζ ((rootPolynomial s 1 : K[X]) : PowerSeries K) =
      ((-1 : PowerSeries K)^(r+1))^s.card *
        PowerSeries.expand r hr.ne' ((rootPolynomial s r : K[X]) : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [rootPolynomial_cons, rootPolynomial_cons, Polynomial.coe_mul, map_mul, ih,
      pow_one, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, translated_linear r hr hz,
      Polynomial.coe_mul, map_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_sub,
      PowerSeries.expand_X, PowerSeries.expand_C, Multiset.card_cons, pow_succ]
    ring

/-- The product over all translations of a monic polynomial in the upstairs
coordinate is the pullback of its resultant, including the leading sign. -/
theorem translated_polynomial [IsAlgClosed K] (ι : R →+* K) (P : R[X]) (hP : P.Monic) :
    EulerRoot.translatedProduct r ζ ((P.map ι : K[X]) : PowerSeries K) =
      ((-1 : PowerSeries K)^(r+1))^P.natDegree *
        PowerSeries.expand r hr.ne' (((powerRoots r P).map ι : K[X]) : PowerSeries K) := by
  let Q := P.map ι
  have hQ : Q.Monic := hP.map ι
  have roots : Q = rootPolynomial Q.roots 1 := by
    simpa [rootPolynomial] using (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ
  have deg : P.natDegree = Q.roots.card := (hP.natDegree_map ι).symm.trans
    (IsAlgClosed.splits Q).natDegree_eq_card_roots
  have eqn := (map_powerRoots ι r P hP).trans (powerRoots_over_closed r Q hQ)
  change EulerRoot.translatedProduct r ζ (Q : PowerSeries K) = _
  rw [eqn, deg, ← translated_roots r hr hz, ← roots]

end GeometricProduct

end OggCES.J0.Weierstrass
