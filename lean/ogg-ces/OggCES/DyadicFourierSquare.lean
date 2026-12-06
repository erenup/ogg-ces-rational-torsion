import OggCES.EulerRoot
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Localization.Ideal

/-!
# Integral Fourier squares at two

The last step of Lemma L2 gives a normalized square root of a series
congruent to one modulo four. Substitution in the Catalan identity constructs
this square root over an arbitrary commutative coefficient ring.
-/

noncomputable section
namespace OggCES.J0.DyadicFourier

open PowerSeries

theorem exists_sqrt_one_add_four {R : Type*} [CommRing R] (W : PowerSeries R)
    (hW : constantCoeff W = 0) :
    ∃ U : PowerSeries R, constantCoeff U = 1 ∧ U ^ 2 = 1 + 4 * W := by
  let G := PowerSeries.map (Nat.castRingHom R) catalanSeries
  have hG : G ^ 2 * X + 1 = G := by
    have eqn := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, map_one, map_X] using eqn
  have hs : HasSubst (-W) := HasSubst.of_constantCoeff_zero' (by simp [hW])
  let e := substAlgHom (R := R) hs
  let c := e G
  have he : c ^ 2 * (-W) + 1 = c := by
    have h := congrArg e hG
    rwa [map_add, map_one, map_mul, map_pow, show e X = -W from substAlgHom_X hs] at h
  refine ⟨1 + 2 * W * c, by simp [hW], ?_⟩
  linear_combination -(4 * W) * he

/-- Coefficientwise divisibility suffices; the square root has constant coefficient one. -/
theorem exists_sqrt_of_coeff_dvd_four {R : Type*} [CommRing R] (V : PowerSeries R)
    (hV : constantCoeff V = 1) (h4 : ∀ n > 0, (4 : R) ∣ coeff n V) :
    ∃ U : PowerSeries R, constantCoeff U = 1 ∧ U ^ 2 = V := by
  classical
  let W : PowerSeries R := mk (fun n ↦ if h : 0 < n then (h4 n h).choose else 0)
  have zero : constantCoeff W = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [W]
  have rep : 1 + 4 * W = V := by
    ext n
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_one,
        map_ofNat, zero, mul_zero, add_zero] using hV.symm
    | succ n =>
      change coeff (n + 1) (1 + C (4 : R) * W) = _
      simpa [W, coeff_one, coeff_C_mul, Nat.succ_ne_zero] using ((h4 _ (Nat.succ_pos n)).choose_spec).symm
  obtain ⟨U, hU, eqn⟩ := exists_sqrt_one_add_four W zero
  exact ⟨U, hU, eqn.trans rep⟩

/-- The square condition in Lemma L2 implies zero Euler pattern at two. -/
theorem pattern_zero_of_coeff_dvd_four (V : PowerSeries ℤ_[2]) (hV : constantCoeff V = 1)
    (h4 : ∀ n > 0, (4 : ℤ_[2]) ∣ coeff n V) : EulerRoot.pattern 2 V = 0 :=
  (EulerRoot.padic_root_iff_pattern_zero 2 V hV).mp (exists_sqrt_of_coeff_dvd_four V hV h4)

end OggCES.J0.DyadicFourier
