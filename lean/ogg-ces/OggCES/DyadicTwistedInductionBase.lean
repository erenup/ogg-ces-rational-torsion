import OggCES.DyadicInteriorHeckePattern
import OggCES.GenusZeroUnitFactorization
import OggCES.RationalOpenUnitShape

/-! # The full base of the odd-level twisted induction -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open ModularCurve CongruenceFourier CubicCharacter CubicDescent IntegralFourier FourierDivisor LargePrime PadicDisc

/-- A rational function on the j-line whose upper half-plane orders are even has
zero binary pattern. At level three its pullback is a modular unit times a square;
the unit has zero pattern on the multiples of three. -/
theorem even_interior_pattern_level_one (f : Functions 1) (inside : InteriorMultiple 2 f) :
    rationalFourierPattern 2 1 f = 0 := by
  let F := Forgetful.pullFunctions (one_dvd 3) f
  have order : InteriorMultiple 2 F := by
    intro z
    simpa only [F, fieldEmbedding_pullFunctions] using inside z
  have div := (open_iff_even_interior (N:=3) (by decide)
    (no_root_neg_one_of_inert (p:=3) dvd_rfl (by decide)) F).mpr order
  obtain ⟨D, hD⟩ := div
  obtain ⟨u, h, unit, fac⟩ := UpstreamModular.unit_factorization_genus_zero (by decide : 3 ∈ genusZeroLevels) 2 F D hD
  funext n
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  have zero : rationalFourierPattern 2 3 u (n*3) = 0 :=
    (RationalUnit.analyticUnits 2 (N:=3) (by decide)).vanishes (by decide) u unit _ (by omega) (dvd_mul_left ..)
  calc
    rationalFourierPattern 2 1 f n = rationalFourierPattern 2 1 f (n*3) :=
      (even_interior_good_prime one_pos f inside Nat.prime_three (by decide) n).symm
    _ = rationalFourierPattern 2 3 F (n*3) := congrFun (pattern_forget (one_dvd 3) 2 f).symm _
    _ = 0 := by
      rw [fac, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, zero, zero_add, nsmul_eq_mul]
      rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

/-- Step 1 of Proposition ind2. Every prime of the level is squared and depleted.
The empty auxiliary set, where the level equals one, is included. -/
theorem twisted_depleted_induction_base {N : ℕ} (np : 0 < N) (odd : Odd N)
    (squares : ∀ p : ℕ, p.Prime → p ∣ N → p^2 ∣ N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (dep : ∀ p : ℕ, p.Prime → p ∣ N → patternU p (rationalFourierPattern 2 N f + twistPattern N c) = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ twistPattern N a = rationalFourierPattern 2 N f + twistPattern N c := by
  by_cases one : N = 1
  · subst N
    exact ⟨c, w, by rw [even_interior_pattern_level_one f inside, zero_add]⟩
  let e := rationalFourierPattern 2 N f + twistPattern N c
  have notTwo (p : ℕ) (d : p ∣ N) : p ≠ 2 := by
    obtain ⟨k, hk⟩ := odd.of_dvd_nat d
    omega
  have depleted (p : ℕ) (pr : p.Prime) (pd : p ∣ N) : Depleted p e := fun n _ ↦ congrFun (dep p pr pd) n
  obtain ⟨p, pr, pd⟩ := Nat.exists_prime_and_dvd one
  have top : e N = 0 := square_zero pr (notTwo p pd) (depleted p pr pd) np (squares p pr pd)
  apply (etaTwist_pattern_iff np e).mpr
  refine ⟨e, top, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.gcd_zero_left, top]
    rfl
  exact gcd_of_depleted_factors e hn (fun s sp good m _ ↦ twisted_even_interior_good_prime np f inside c w sp good m)
    (fun q qr _ qd ↦ ⟨notTwo q qd, squares q qr qd, depleted q qr qd⟩)

end OggCES.J0.DyadicCharacter

