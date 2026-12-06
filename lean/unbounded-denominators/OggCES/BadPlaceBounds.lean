module

public import OggCES.RationalBranchExpansion
public import OggCES.FourierDivisorToDisc

/-! Simultaneous denominators of normalized roots at finite places. The divisor
hypothesis is on the rational affine normalization, not on local germs. -/
@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries
open scoped Polynomial

variable {N p n : ℕ} [Fact p.Prime]

/-- The local polynomial roots and their divisibility into a single actual
holomorphic modular form expansion. -/
structure ClearingAt (z : (Weierstrass.Frac p)ˣ) (n : ℕ) (P : ℤ[X])
    extends RadicalPair (fractionReduction z) n where
  numerator_cleared : (num : Weierstrass.Series p) ∣ map (Int.castRingHom ℤ_[p]) (PoleClearing.integralClearingForm P)
  denominator_cleared : (den : Weierstrass.Series p) ∣ map (Int.castRingHom ℤ_[p]) (PoleClearing.integralClearingForm P)

/-- For any finite family of bad places one integer clearing polynomial
contains the initial complex clearing factor and works at all places,
using just the orders of the rational open divisor. -/
theorem clearing_at_bad_primes (hN : N ≠ 0) (hn : 0 < n) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x n) {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) [∀ i, Fact (prime i).Prime] (A : ℤ[X]) (an : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∀ i, Nonempty (ClearingAt (fourierUnit (prime i) x nx) n P) := by
  obtain ⟨P,np,div,cleared⟩ := common_reduced_denominator x nx prime A an
  refine ⟨P,np,div,fun i ↦ ?_⟩
  obtain ⟨H⟩ := FourierDivisor.radical_pair_at_prime hN hn x nx divisor (prime i)
  let z := fourierUnit (prime i) x nx
  let D := fractionReduction z
  have pn : H.num ∣ D.num * D.den := dvd_mul_of_dvd_left (H.numPow ▸ dvd_pow_self _ hn.ne') _
  have qn : H.den ∣ D.num * D.den := dvd_mul_of_dvd_right (H.denPow ▸ dvd_pow_self _ hn.ne') _
  have both := (cleared i).trans (map_dvd (map (Int.castRingHom ℤ_[prime i]))
    (PoleClearing.clearedJSeries_dvd_integralClearingForm P))
  exact ⟨⟨H, (map_dvd Polynomial.coeToPowerSeries.ringHom pn).trans both,
    (map_dvd Polynomial.coeToPowerSeries.ringHom qn).trans both⟩⟩

private theorem tame_root (hn : n.Prime) (ne : p ≠ n) (V : Weierstrass.Series p) (v0 : constantCoeff V = 1) :
    ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧ H^n = V := by
  have unit : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes Fact.out hn).mpr ne))
  obtain ⟨H,c,h⟩ := LocalRoot.exists_root_of_isUnit n hn.pos unit V v0
  exact ⟨H,c,h⟩

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

private theorem transport_cleared {D : ℤ_[p][X]} {P : ℤ[X]} (j : ℤ_[p] →+* R)
    (h : (D : Weierstrass.Series p) ∣ map (Int.castRingHom ℤ_[p]) (PoleClearing.integralClearingForm P)) :
    map j (D : Weierstrass.Series p) ∣ map (Int.castRingHom R) (PoleClearing.integralClearingForm P) := by
  have eqn (F : PowerSeries ℤ) : map j (map (Int.castRingHom ℤ_[p]) F) = map (Int.castRingHom R) F := by ext; simp
  exact eqn _ ▸ map_dvd (map j) h

/-- Bound for the original normalized root. At primes unequal to the
radical prime the integral root of the unit factor is supplied by Hensel. -/
theorem ClearingAt.single {P : ℤ[X]} (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (hn : n.Prime)
    (T : ClearingAt (fourierUnit p x nx) n P) (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (j : ℤ_[p] →+* R) (i : R →+* K) (inj : Function.Injective (i.comp j))
    (S : PowerSeries K) (s0 : constantCoeff S = 1) (branch : S^n = map (Rat.castHom K) G)
    (wild : p = n → ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧
      H^n = (Weierstrass.unitPart (fourierUnit p x nx)).val) :
    ∃ c : K, c ≠ 0 ∧ ∃ W : PowerSeries R,
      map (Int.castRingHom K) (PoleClearing.integralClearingForm P) * S = C c * map i W := by
  let z := fourierUnit p x nx
  have ub : ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧ H^n = (Weierstrass.unitPart z).val := by
    by_cases e : p = n
    · exact wild e
    · exact tame_root hn e _ (Weierstrass.constant_unitPart z)
  obtain ⟨U,u₀,up⟩ := ub
  have aux := T.toRadicalPair.clear_root hn.pos j i inj _ S (hG.at_prime x nx _ inj) s0 branch
    (map j U) (show j (constantCoeff U) = 1 by rw [u₀,map_one])
    (by rw [← map_pow,up]) _ (transport_cleared j T.denominator_cleared)
  have eqn (F : PowerSeries ℤ) : map i (map (Int.castRingHom R) F) = map (Int.castRingHom K) F := by ext; simp
  simpa only [eqn] using aux

/-- Bound for a translated quotient of the root. At the radical prime the
input is precisely the supported-pattern factorization of the unit, and
the invariant series in Xʳ disappears on translating by ζ. -/
theorem ClearingAt.translated {P : ℤ[X]} (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (hn : n.Prime)
    (T : ClearingAt (fourierUnit p x nx) n P) (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (j : ℤ_[p] →+* R) (i : R →+* K) (inj : Function.Injective (i.comp j))
    {r : ℕ} (hr : r ≠ 0) (ζ : R) (phase : ζ^r = 1) (S : PowerSeries K) (s0 : constantCoeff S = 1)
    (branch : S^n * map (Rat.castHom K) G = rescale (i ζ) (map (Rat.castHom K) G))
    (wild : p = n → ∃ V H : Weierstrass.Series p, constantCoeff H = 1 ∧
      (Weierstrass.unitPart (fourierUnit p x nx)).val = expand r hr V * H^n) :
    let F := map (Int.castRingHom R) (PoleClearing.integralClearingForm P)
    ∃ W : PowerSeries R, map i W = map i (F * rescale ζ F) * S := by
  let z := fourierUnit p x nx
  let V := (Weierstrass.unitPart z).val
  have factor : ∃ B H : Weierstrass.Series p, constantCoeff H = 1 ∧ V = expand r hr B * H^n := by
    by_cases e : p = n
    · exact wild e
    · obtain ⟨H,h₀,hH⟩ := tame_root hn e V (Weierstrass.constant_unitPart z)
      exact ⟨1,H,h₀,by rw [map_one,one_mul,hH]⟩
  obtain ⟨B,H,h₀,hH⟩ := factor
  obtain ⟨U,u₀,up⟩ := LocalRoot.translated_ratio_root j r n hr ζ phase V B H h₀ hH
  exact T.toRadicalPair.clear_translate hn.pos j i inj _ S (hG.at_prime x nx _ inj) ζ s0 branch U.val u₀ up _
    (transport_cleared j T.numerator_cleared) (transport_cleared j T.denominator_cleared)

end OggCES.J0.PadicDisc
