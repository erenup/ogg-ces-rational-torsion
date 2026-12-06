import OggCES.DyadicFourierLocalization
import OggCES.TateJLevelGerms
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # The dyadic square criterion in the fraction field of the Fourier disc -/

noncomputable section
namespace OggCES.J0.DyadicFourier

open PowerSeries
open scoped Polynomial

private abbrev toLocal := algebraMap Series localRing
private abbrev toFrac := algebraMap Series (Weierstrass.Frac 2)
private abbrev fromLocal := algebraMap localRing (Weierstrass.Frac 2)

private theorem local_two_ne_zero : (2 : localRing) ≠ 0 := by
  intro h
  exact prime_two_series.ne_zero ((IsLocalization.injective localRing
    verticalIdeal.primeCompl_le_nonZeroDivisors) (by simpa only [map_ofNat, map_zero] using h))

private theorem local_two_nonunit : ¬ IsUnit (2 : localRing) := by
  intro h
  have hu : IsUnit (toLocal 2) := by simpa only [map_ofNat] using h
  exact (IsLocalization.AtPrime.isUnit_to_map_iff localRing verticalIdeal 2).mp hu
    ((mem_vertical_iff _).mpr dvd_rfl)

private theorem local_one_add_four_unit (w : localRing) : IsUnit (1 + 4 * w) := by
  have hu : ¬ IsUnit (-(4 * w)) := fun u ↦ local_two_nonunit
    (isUnit_of_dvd_unit (show (2 : localRing) ∣ -(4 * w) from ⟨-2 * w, by ring⟩) u)
  simpa only [sub_neg_eq_add] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(4*w)) hu

/-- A nonunit factor cannot change the order of a unit times a power of two. -/
private theorem content_le {i j : ℕ} {u v : localRing} (hu : IsUnit u)
    (h : (2 : localRing)^i * u = 2^j * v) : j ≤ i := by
  by_contra! lt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  have eqn : (2 : localRing)^i * u = 2^i * (2 * (2^k * v)) := by
    rw [h, hk, pow_add, pow_succ]
    ring
  have hd : (2 : localRing) ∣ u := ⟨2^k * v, mul_left_cancel₀ (pow_ne_zero i local_two_ne_zero) eqn⟩
  exact local_two_nonunit (isUnit_of_dvd_unit hd hu)

private theorem integral_scalar (n : ℤ_[2]) (hn : n ≠ 0) :
    toLocal (C n) = (2 : localRing)^n.valuation * toLocal (C (n.unitCoeff hn : ℤ_[2])) := by
  calc
    _ = toLocal (C ((n.unitCoeff hn : ℤ_[2]) * 2^n.valuation)) :=
      congrArg (fun x : ℤ_[2] ↦ toLocal (C x)) (PadicInt.unitCoeff_spec hn)
    _ = _ := by simp only [map_mul, map_pow, map_ofNat]; ring

private theorem core_unit (a : ℕ) (P : Polynomial ℤ_[2])
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2])) :
    IsUnit (toLocal ((X : Series)^a * (P : Series)^2)) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff localRing verticalIdeal _).mpr
  change reduction ((X : Series)^a * (P : Series)^2) ≠ 0
  have h : reduction (P : Series) = X ^ P.natDegree := by
    change PowerSeries.map (Ideal.Quotient.mk _) (P : Series) = _
    rw [← Polynomial.polynomial_map_coe, hP.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
    rfl
  rw [map_mul, map_pow, map_pow, PowerSeries.map_X, h]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))

/-- Lemma L2. The positive and negative powers of the cusp parameter are
written on opposite sides of the decomposition. The scalar is an arbitrary
nonzero 2-adic number. The congruence at the vertical prime is stated in the
fraction field, with its witness in the local ring at (2). -/
theorem normalized_square_in_fraction_field (ξ : Weierstrass.Frac 2) (c : ℚ_[2])
    (hc : c ≠ 0) (V : Series) (hV : constantCoeff V = 1) (a b : ℕ)
    (P Q : Polynomial ℤ_[2])
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]))
    (hQ : Q.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[2]))
    (decomp : ξ * algebraMap Series (Weierstrass.Frac 2) (X^b * (Q : Series)^2) =
      TateLevel.padicConstants 2 c * algebraMap Series (Weierstrass.Frac 2) (V * (X^a * (P : Series)^2)))
    (w : localRing) (congruent : ξ = 1 + 4 * algebraMap localRing (Weierstrass.Frac 2) w) :
    a + 2 * P.natDegree = b + 2 * Q.natDegree ∧
      ∃ U : Series, constantCoeff U = 1 ∧ U ^ 2 = V := by
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective ℤ_[2] c
  have hn : n ≠ 0 := by
    rintro rfl
    exact hc (by simpa only [map_zero, zero_div] using hnd.symm)
  have hd0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdK : algebraMap ℤ_[2] ℚ_[2] d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr hd0
  have scalar : toFrac (C n) = TateLevel.padicConstants 2 c * toFrac (C d) := by
    have h := congrArg (TateLevel.padicConstants 2) ((div_eq_iff hdK).mp hnd)
    simpa only [TateLevel.padicConstants, map_mul, IsFractionRing.lift_algebraMap, RingHom.comp_apply] using h
  let A : Series := V * (X^a * (P : Series)^2)
  let B : Series := X^b * (Q : Series)^2
  have eqn : toLocal (C n) * toLocal A = (1 + 4*w) * toLocal (C d) * toLocal B := by
    apply IsFractionRing.injective localRing (Weierstrass.Frac 2)
    simp only [map_mul, map_add, map_one, map_ofNat, ← IsScalarTower.algebraMap_apply]
    change toFrac (C n) * toFrac A = (1 + 4 * fromLocal w) * toFrac (C d) * toFrac B
    rw [scalar, ← congruent, mul_right_comm ξ, mul_assoc, decomp]
    ring
  let u := n.unitCoeff hn
  let v := d.unitCoeff hd0
  let s := toLocal (C (u : ℤ_[2]))
  let t := toLocal (C (v : ℤ_[2]))
  have hs : IsUnit s := (u.isUnit.map C).map toLocal
  have ht : IsUnit t := (v.isUnit.map C).map toLocal
  have hA : IsUnit (toLocal A) := by
    dsimp only [A]
    rw [map_mul]
    exact ((isUnit_iff_constantCoeff.mpr (hV ▸ isUnit_one)).map toLocal).mul (core_unit a P hP)
  have hB : IsUnit (toLocal B) := core_unit b Q hQ
  have eqn' : (2 : localRing)^n.valuation * (s * toLocal A) =
      2^d.valuation * ((1 + 4*w) * t * toLocal B) := by
    rw [integral_scalar n hn, integral_scalar d hd0] at eqn
    change (2^n.valuation * s) * toLocal A = (1+4*w) * (2^d.valuation * t) * toLocal B at eqn
    linear_combination eqn
  have ord : n.valuation = d.valuation := le_antisymm
    (content_le (((local_one_add_four_unit w).mul ht).mul hB) eqn'.symm)
    (content_le (hs.mul hA) eqn')
  rw [ord] at eqn'
  have noContent := mul_left_cancel₀ (pow_ne_zero d.valuation local_two_ne_zero) eqn'
  let k := u / v
  have hk : toLocal (C (k : ℤ_[2])) * t = s := by
    change toLocal (C (↑(u / v) : ℤ_[2])) * toLocal (C (v : ℤ_[2])) = toLocal (C (u : ℤ_[2]))
    rw [← map_mul, ← map_mul, ← Units.val_mul, div_mul_cancel]
  have hD : toLocal (C (k : ℤ_[2])) * toLocal A - toLocal B = 4 * (w * toLocal B) := by
    apply mul_right_cancel₀ ht.ne_zero
    rw [← hk] at noContent
    linear_combination noContent
  apply normalized_square_of_local_preparation k V hV a b P Q hP hQ
  refine ⟨w * toLocal B, ?_⟩
  change toLocal (((C (k : ℤ_[2]) * V) * X^a * (P : Series)^2) - B) = _
  rw [map_sub, show (C (k : ℤ_[2]) * V) * X^a * (P : Series)^2 = C (k : ℤ_[2]) * A by
    dsimp only [A]; ring, map_mul]
  exact hD

end OggCES.J0.DyadicFourier
