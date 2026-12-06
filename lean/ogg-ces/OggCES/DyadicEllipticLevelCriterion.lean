import OggCES.DyadicEllipticInterior
import OggCES.DyadicInertJShift
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Factorization.Induction

/-! # The level criterion for the order-two elliptic locus -/

namespace OggCES.J0.DyadicCharacter
open FourierDivisor LargePrime

private theorem root_iff_square (N : ℕ) :
    (∃ x : ZMod N, x^2 = -1) ↔ IsSquare (-1 : ZMod N) := by
  constructor <;> rintro ⟨x,h⟩ <;> exact ⟨x, by simpa only [pow_two] using h.symm⟩

/-- Lift a root of −1 integrally. For odd p = 2b−1, substituting
y = x + bx(x²+1) contributes a second factor divisible by p. -/
private theorem lift_integral_root {p : ℕ} (odd : Odd p) {a : ℕ} (ha : 0 < a) {x : ℤ}
    (root : (p:ℤ)^a ∣ x^2+1) : ∃ y : ℤ, (p:ℤ)^(a+1) ∣ y^2+1 := by
  obtain ⟨k,hk⟩ := odd
  let b : ℤ := k+1
  have hb : 2*b-1 = (p:ℤ) := by
    dsimp [b]
    rw [hk]
    push_cast
    ring
  have dp : (p:ℤ) ∣ x^2+1 := (dvd_pow_self _ ha.ne').trans root
  let c := (2*b+b^2*x^2)*(x^2+1)-(p:ℤ)
  have dc : (p:ℤ) ∣ c := dvd_sub (dvd_mul_of_dvd_right dp _) dvd_rfl
  refine ⟨x + b*x*(x^2+1), ?_⟩
  have eqn : (x + b*x*(x^2+1))^2+1 = (x^2+1)*c := by
    dsimp [c]
    rw [← hb]
    ring
  rw [eqn,pow_succ]
  exact mul_dvd_mul root dc

private theorem root_at_odd_prime_power {p : ℕ} (prime : p.Prime) (odd : Odd p)
    (good : p%4 ≠ 3) (a : ℕ) : IsSquare (-1 : ZMod (p^(a+1))) := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,hx⟩ := (root_iff_square p).mpr (ZMod.exists_sq_eq_neg_one_iff.mpr good)
  have zroot : (p:ℤ) ∣ (x.cast:ℤ)^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [Int.cast_add,Int.cast_pow,ZMod.intCast_zmod_cast,Int.cast_one,hx,neg_add_cancel]
  have lift (e : ℕ) : ∃ y : ℤ, (p:ℤ)^(e+1) ∣ y^2+1 := by
    induction e with
    | zero => exact ⟨x.cast,by simpa using zroot⟩
    | succ e ih =>
      obtain ⟨y,hy⟩ := ih
      exact lift_integral_root odd (Nat.succ_pos _) hy
  obtain ⟨y,hy⟩ := lift a
  apply (root_iff_square _).mp
  refine ⟨(y : ZMod (p^(a+1))), ?_⟩
  have div : ((p^(a+1):ℕ):ℤ) ∣ y^2+1 := by simpa using hy
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  push_cast at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- The two obstructions to a square root of −1 modulo a positive level are
a factor four and a prime divisor congruent to three modulo four. -/
theorem root_neg_one_level_iff {N : ℕ} (np : 0 < N) :
    (∃ x : ZMod N, x^2 = -1) ↔ ¬4∣N ∧ ∀ p, p.Prime → p∣N → p%4 ≠ 3 := by
  constructor
  · intro root
    refine ⟨fun dv ↦ no_root_neg_one_of_four dv root,?_⟩
    intro p prime dv inert
    let : Fact p.Prime := ⟨prime⟩
    exact no_root_neg_one_of_inert dv inert root
  · apply (root_iff_square N).mpr ∘ ?_
    revert np
    induction N using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
    | prime_pow p a pp ap =>
      rintro _ ⟨four,good⟩
      by_cases eq2 : p = 2
      · subst p
        have e : a = 1 := by
          by_contra ne
          exact four (show 2^2 ∣ 2^a from pow_dvd_pow 2 (by omega))
        subst a
        decide
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
        exact root_at_odd_prime_power pp (pp.odd_of_ne_two eq2)
          (good p pp (dvd_pow_self p (Nat.succ_ne_zero _))) a
    | coprime a b ha hb cop ia ib =>
      rintro _ ⟨four,good⟩
      have da : a ∣ a*b := dvd_mul_right a b
      have db : b ∣ a*b := dvd_mul_left b a
      exact ZMod.isSquare_neg_one_mul cop
        (ia (by omega) ⟨fun h ↦ four (h.trans da),fun p hp hd ↦ good p hp (hd.trans da)⟩)
        (ib (by omega) ⟨fun h ↦ four (h.trans db),fun p hp hd ↦ good p hp (hd.trans db)⟩)

/-- If the level admits no root of −1, j−1728 is a rational modular unit
times a rational square on X₀(N). -/
theorem jMinus1728_split_of_no_root {N : ℕ} (np : 0 < N)
    (h : ¬ ∃ x : ZMod N, x^2 = -1) :
    Splits (openDivisor np.ne') 2 (jMinus1728 N) := by
  by_cases four : 4∣N
  · exact jMinus1728_split_of_small_divisor np (Or.inr (Or.inl four))
  have bad : ¬ ∀ p, p.Prime → p∣N → p%4 ≠ 3 := fun good ↦ h ((root_neg_one_level_iff np).mpr ⟨four,good⟩)
  push Not at bad
  obtain ⟨p,_,dp,inert⟩ := bad
  have cast : (p:ZMod 4) = -1 := by
    apply ZMod.val_injective
    simpa using inert
  exact jMinus1728_split_of_inert_divisor np dp cast

end OggCES.J0.DyadicCharacter

