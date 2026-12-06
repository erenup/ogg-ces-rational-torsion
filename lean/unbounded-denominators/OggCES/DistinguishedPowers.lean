module

public import OggCES.WeierstrassUnitPart
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Powers of distinguished polynomials from the open p-adic disc

The multiplicities determine the monic root in the algebraic closure.
Uniqueness descends it to the fraction field, and Gauss's lemma descends
its coefficients to the original integer ring.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0.Weierstrass

open Polynomial
open scoped Polynomial

private theorem monic_pow_injective {L : Type*} [Field L] [IsAlgClosed L] {n : ℕ}
    (hn : 0 < n) {A B : L[X]} (hA : A.Monic) (hB : B.Monic) (h : A^n = B^n) : A = B := by
  classical
  have eqn := congrArg Polynomial.roots h
  simp only [roots_pow] at eqn
  have hr : A.roots = B.roots := by
    ext a
    have hc := congrArg (Multiset.count a) eqn
    simp only [Multiset.count_nsmul] at hc
    exact Nat.eq_of_mul_eq_mul_left hn hc
  rw [(IsAlgClosed.splits A).eq_prod_roots_of_monic hA,
    (IsAlgClosed.splits B).eq_prod_roots_of_monic hB, hr]

/-- A monic polynomial over an integrally closed domain is a power whenever
every geometric root multiplicity is divisible by the given exponent.
The geometric field is any algebraically closed Galois extension of the
fraction field. -/
theorem monic_power_of_rootMultiplicities {R K L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [IsAlgClosed L] [IsGalois K L] {n : ℕ} (hn : 0 < n)
    (P : R[X]) (hP : P.Monic)
    (mult : ∀ a : L, n ∣ rootMultiplicity a ((P.map (algebraMap R K)).map (algebraMap K L))) :
    ∃ Q : R[X], Q.Monic ∧ Q^n = P := by
  classical
  let j := algebraMap K L
  let i := algebraMap R K
  let A := (P.map i).map j
  have hA : A.Monic := (hP.map i).map j
  obtain ⟨s,hs⟩ := A.roots.exists_smul_of_dvd_count (k := n)
    (fun a _ ↦ by rw [count_roots]; exact mult a)
  let B := (s.map (fun a : L ↦ X - C a)).prod
  have hB : B.Monic := monic_multiset_prod_of_monic s _ fun a _ ↦ monic_X_sub_C a
  have e : B^n = A := by
    rw [(IsAlgClosed.splits A).eq_prod_roots_of_monic hA,hs,Multiset.map_nsmul,Multiset.prod_nsmul]
  have coeffs : B ∈ lifts j := by
    apply (lifts_iff_coeff_lifts B).mpr
    intro m
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.coeff m)).mpr
    intro σ
    have fix : B.map σ.toRingHom = B := by
      apply monic_pow_injective hn (hB.map _) hB
      rw [← Polynomial.map_pow,e]
      change ((P.map i).map j).map σ.toRingHom = (P.map i).map j
      rw [Polynomial.map_map]
      congr 1
      ext x
      exact σ.commutes x
    change σ.toRingHom (B.coeff m) = B.coeff m
    rw [← coeff_map, fix]
  obtain ⟨D,hD,_,monD⟩ := lifts_and_natDegree_eq_and_monic coeffs hB
  have dpow : D^n = P.map i := by
    apply Polynomial.map_injective j j.injective
    rw [Polynomial.map_pow,hD,e]
  obtain ⟨Q,hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP
    (show D ∣ P.map i by rw [← dpow]; exact dvd_pow_self _ hn.ne')
  have qmap : Q.map i = D := by simpa [monD.leadingCoeff,i] using hQ
  refine ⟨Q, ((IsFractionRing.injective R K).monic_map_iff).mpr (qmap ▸ monD),?_⟩
  apply Polynomial.map_injective i (IsFractionRing.injective R K)
  rw [Polynomial.map_pow,qmap,dpow]


/-- Polynomial as viewed on the algebraic p-adic disc. -/
abbrev discPolynomial {p : ℕ} [Fact p.Prime] (P : ℤ_[p][X]) : (PadicAlgCl p)[X] :=
  (P.map (algebraMap ℤ_[p] ℚ_[p])).map (algebraMap ℚ_[p] (PadicAlgCl p))

/-- Every geometric root of a distinguished polynomial lies in the open unit disc. -/
theorem norm_lt_one_of_distinguished_root {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {a : PadicAlgCl p}
    (ha : (discPolynomial P).IsRoot a) : ‖a‖ < 1 := by
  by_contra! h
  let d := P.natDegree
  let j := (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p])
  let term := fun i ↦ j (P.coeff i) * a^i
  have top : ‖a‖^d > 0 := pow_pos (by linarith) _
  have small (i : ℕ) (hi : i < d) : ‖term i‖ < ‖a‖^d := by
    have hc : ‖j (P.coeff i)‖ < 1 := by
      change ‖((P.coeff i : ℚ_[p]) : PadicAlgCl p)‖ < 1
      rw [PadicAlgCl.norm_extends,PadicInt.norm_coe]
      exact PadicInt.mem_nonunits.mp ((IsLocalRing.mem_maximalIdeal _).mp (hP.mem hi))
    rw [show term i = j (P.coeff i) * a^i from rfl,norm_mul,norm_pow]
    calc ‖j (P.coeff i)‖ * ‖a‖^i < 1 * ‖a‖^i :=
           mul_lt_mul_of_pos_right hc (pow_pos (by linarith) _)
         _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ h hi.le
  have dom (s : Finset ℕ) (hs : ∀ i ∈ s, i < d) : ‖∑ i ∈ s, term i‖ < ‖a‖^d := by
    induction s using Finset.induction_on with
    | empty => simpa using top
    | insert b s hb ih =>
      rw [Finset.sum_insert hb]
      exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt
        (max_lt (small b (hs _ (Finset.mem_insert_self ..)))
          (ih (fun i hi ↦ hs _ (Finset.mem_insert_of_mem hi))))
  have val : P.eval₂ j a = 0 := by
    change (((P.map _).map _).eval a) = 0 at ha
    rwa [Polynomial.map_map,← eval₂_eq_eval_map] at ha
  rw [eval₂_eq_sum_range, Finset.sum_range_succ,
    show P.coeff P.natDegree = 1 from hP.monic.leadingCoeff,map_one,one_mul] at val
  have eqn : ∑ i ∈ Finset.range d, term i = -(a^d) := eq_neg_of_add_eq_zero_left val
  have bound := dom (Finset.range d) (fun i hi ↦ Finset.mem_range.mp hi)
  rw [eqn,norm_neg,norm_pow] at bound
  exact bound.false

/-- Divisibility of the multiplicities in the open disc suffices to extract
the entire distinguished factor over the p-adic integers. -/
theorem distinguished_power_of_disc_orders {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (P : ℤ_[p][X]) (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (orders : ∀ a : PadicAlgCl p, ‖a‖ < 1 → n ∣ rootMultiplicity a (discPolynomial P)) :
    ∃ Q : ℤ_[p][X], Q.Monic ∧ Q^n = P := by
  apply monic_power_of_rootMultiplicities (K := ℚ_[p]) (L := PadicAlgCl p) hn P hP.monic
  intro a
  by_cases ha : (discPolynomial P).IsRoot a
  · exact orders a (norm_lt_one_of_distinguished_root hP ha)
  · simp [show rootMultiplicity a (discPolynomial P) = 0 from rootMultiplicity_eq_zero ha]

end OggCES.J0.Weierstrass
