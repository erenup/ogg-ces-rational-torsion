import OggCES.DyadicFourierSquare
import OggCES.WeierstrassUnitPart
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Divisibility on the Fourier disc at the generic point of the fibre at two -/

noncomputable section
namespace OggCES.J0.DyadicFourier

open PowerSeries
open scoped Polynomial

abbrev Series := Weierstrass.Series 2
abbrev reduction := PowerSeries.map (IsLocalRing.residue ℤ_[2])
abbrev verticalIdeal : Ideal Series := RingHom.ker reduction
instance : verticalIdeal.IsPrime := RingHom.ker_isPrime reduction
abbrev localRing := Localization.AtPrime verticalIdeal

private theorem two_in_maximal : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem mem_vertical_iff (a : Series) : a ∈ verticalIdeal ↔ (2 : Series) ∣ a := by
  change reduction a = 0 ↔ _
  constructor
  · intro h
    have hd (n : ℕ) : (2 : ℤ_[2]) ∣ coeff n a := by
      apply Ideal.mem_span_singleton.mp
      change coeff n a ∈ Ideal.span {((2 : ℕ) : ℤ_[2])}
      rw [← PadicInt.maximalIdeal_eq_span_p, ← IsLocalRing.residue_eq_zero_iff]
      simpa only [reduction, coeff_map, map_zero] using congrArg (coeff n) h
    choose t ht using hd
    refine ⟨mk t, PowerSeries.ext fun n ↦ ?_⟩
    change coeff n a = coeff n (C (2 : ℤ_[2]) * mk t)
    simpa only [coeff_C_mul, coeff_mk] using ht n
  · rintro ⟨b, rfl⟩
    have h : IsLocalRing.residue ℤ_[2] 2 = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr two_in_maximal
    change reduction (C (2 : ℤ_[2]) * b) = 0
    rw [map_mul, PowerSeries.map_C, h, map_zero, zero_mul]

theorem prime_two_series : Prime (2 : Series) := by
  have nz : (2 : Series) ≠ 0 := by
    intro h
    exact (NeZero.ne (2 : ℤ_[2])) (by simpa only [map_ofNat, map_zero] using congrArg constantCoeff h)
  apply (Ideal.span_singleton_prime nz).mp
  have h : Ideal.span {(2 : Series)} = verticalIdeal := by
    ext a
    rw [Ideal.mem_span_singleton, mem_vertical_iff]
  rw [h]
  infer_instance

/-- Clearing a denominator outside (2) preserves divisibility by every power of two. -/
theorem dvd_of_local_dvd (n : ℕ) (f : Series)
    (h : (2 : localRing) ^ n ∣ algebraMap Series localRing f) : (2 : Series) ^ n ∣ f := by
  let I : Ideal Series := Ideal.span {(2 : Series) ^ n}
  have hf : algebraMap Series localRing f ∈ I.map (algebraMap Series localRing) := by
    simpa only [I, Ideal.map_span, Set.image_singleton, map_pow, map_ofNat,
      Ideal.mem_span_singleton] using h
  obtain ⟨s, hs, hf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    verticalIdeal.primeCompl localRing I f).mp hf
  exact prime_two_series.pow_dvd_of_dvd_mul_left n
    (fun d ↦ hs ((mem_vertical_iff s).mpr d)) (Ideal.mem_span_singleton.mp hf)

private theorem distinguished_mod_four (P : Polynomial ℤ_[2])
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2])) :
    ∃ w : Series, (P : Series) ^ 2 = X ^ (2 * P.natDegree) + 4 * w := by
  have h : reduction (P : Series) = X ^ P.natDegree := by
    change PowerSeries.map (Ideal.Quotient.mk _) (P : Series) = _
    rw [← Polynomial.polynomial_map_coe, hP.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
    rfl
  have hdiv : (2 : Series) ∣ (P : Series) - X ^ P.natDegree := by
    apply (mem_vertical_iff _).mp
    change reduction ((P : Series) - X ^ P.natDegree) = 0
    rw [map_sub, h, map_pow, PowerSeries.map_X, sub_self]
  obtain ⟨t, ht⟩ := hdiv
  have eqn : (P : Series) = X ^ P.natDegree + 2 * t := by linear_combination ht
  refine ⟨t * (X ^ P.natDegree + t), ?_⟩
  rw [eqn, two_mul P.natDegree, pow_add]
  ring

set_option maxHeartbeats 1400000 in
private theorem square_of_shift_congruence (c : ℤ_[2]ˣ) (V : Series)
    (hV : constantCoeff V = 1) (a b : ℕ)
    (h : (4 : Series) ∣ (C (c : ℤ_[2]) * V) * X ^ a - X ^ b) :
    a = b ∧ ∃ U : Series, constantCoeff U = 1 ∧ U ^ 2 = V := by
  have hred : reduction ((C (c : ℤ_[2]) * V) * X ^ a - X ^ b) = 0 := by
    exact (mem_vertical_iff _).mpr ((show (2 : Series) ∣ 4 from ⟨2, by norm_num⟩).trans h)
  rw [map_sub, sub_eq_zero, map_mul, map_pow, map_pow, PowerSeries.map_X] at hred
  have ord0 : (reduction (C (c : ℤ_[2]) * V)).order = 0 := by
    by_contra he
    have hunit : IsUnit (reduction (C (c : ℤ_[2]) * V)) :=
      ((c.isUnit.map C).mul (isUnit_iff_constantCoeff.mpr (hV ▸ isUnit_one))).map reduction
    exact (isUnit_iff_constantCoeff.mp hunit).ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp he)
  have balance : a = b := by
    have e := congrArg PowerSeries.order hred
    simpa only [order_mul, ord0, order_X_pow, zero_add, Nat.cast_inj] using e
  refine ⟨balance, exists_sqrt_of_coeff_dvd_four V hV ?_⟩
  subst b
  have hX : ¬ (2 : Series) ∣ X ^ a := by
    intro h
    have he : reduction (X ^ a) = 0 := (mem_vertical_iff _).mpr h
    rw [map_pow, PowerSeries.map_X] at he
    exact pow_ne_zero _ PowerSeries.X_ne_zero he
  have hpow : (2 : Series) ^ 2 ∣ (C (c : ℤ_[2]) * V - 1) * X ^ a := by
    simpa only [sub_mul, one_mul, show (2 : Series) ^ 2 = 4 by norm_num] using h
  obtain ⟨t, ht⟩ := prime_two_series.pow_dvd_of_dvd_mul_right 2 hX hpow
  intro n hn
  have hc := congrArg (coeff n) ht
  rw [show (2 : Series) ^ 2 = C (4 : ℤ_[2]) by rw [map_ofNat]; norm_num] at hc
  rw [map_sub, coeff_C_mul, coeff_one, if_neg hn.ne', sub_zero, coeff_C_mul] at hc
  refine ⟨(↑c⁻¹ : ℤ_[2]) * coeff n t, ?_⟩
  calc
    _ = (↑c⁻¹ : ℤ_[2]) * ((c : ℤ_[2]) * coeff n V) := by simp
    _ = _ := by rw [hc]; ring

/-- Lemma L2 in denominator-cleared form. The powers of the Fourier parameter
on the two sides allow an arbitrary signed cusp order. Both distinguished
factors may have positive degree. -/
theorem normalized_square_of_local_preparation (c : ℤ_[2]ˣ) (V : Series)
    (hV : constantCoeff V = 1) (a b : ℕ) (P Q : Polynomial ℤ_[2])
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]))
    (hQ : Q.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]))
    (h : (4 : localRing) ∣ algebraMap Series localRing
      ((C (c : ℤ_[2]) * V) * X ^ a * (P : Series) ^ 2 - X ^ b * (Q : Series) ^ 2)) :
    a + 2 * P.natDegree = b + 2 * Q.natDegree ∧
      ∃ U : Series, constantCoeff U = 1 ∧ U ^ 2 = V := by
  obtain ⟨u, hu⟩ := distinguished_mod_four P hP
  obtain ⟨v, hv⟩ := distinguished_mod_four Q hQ
  have hdiv := dvd_of_local_dvd 2 _ (by simpa only [show (2 : localRing) ^ 2 = 4 by norm_num] using h)
  obtain ⟨w, hw⟩ := hdiv
  rw [hu, hv] at hw
  apply square_of_shift_congruence c V hV
  refine ⟨w - (C (c : ℤ_[2]) * V) * X ^ a * u + X ^ b * v, ?_⟩
  simp only [pow_add]
  linear_combination hw

end OggCES.J0.DyadicFourier
