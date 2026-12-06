import OggCES.QuadraticCharacterRealization
import OggCES.QuadraticDirichletCRT
import OggCES.DyadicEllipticLevelCriterion

/-! # Unit realization at odd levels with at most one inert prime divisor -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier

/-- The level has at most one distinct prime divisor congruent to three modulo four. -/
def AtMostOneInertPrime (N : ℕ) : Prop :=
  Set.Subsingleton {p : ℕ | p.Prime ∧ p ∣ N ∧ p % 4 = 3}

theorem AtMostOneInertPrime.of_dvd {M N : ℕ} (h : AtMostOneInertPrime N) (d : M ∣ N) :
    AtMostOneInertPrime M := by
  intro p hp q hq
  exact h ⟨hp.1, hp.2.1.trans d, hp.2.2⟩ ⟨hq.1, hq.2.1.trans d, hq.2.2⟩

private theorem even_character_of_split_level {N : ℕ} (np : 0 < N) (odd : Odd N)
    (split : ∀ p : ℕ, p.Prime → p ∣ N → p % 4 ≠ 3)
    (χ : (ZMod N)ˣ →* towerˣ) (sq : ∀ t, χ t ^ 2 = 1) : χ (-1) = 1 := by
  have four : ¬4 ∣ N := by obtain ⟨k, hk⟩ := odd; omega
  obtain ⟨x, hx⟩ := (root_neg_one_level_iff np).mpr ⟨four, split⟩
  have xx : x * x = -1 := (pow_two x).symm.trans hx
  let u : (ZMod N)ˣ := ⟨x, -x, by rw [mul_neg, xx, neg_neg], by rw [neg_mul, xx, neg_neg]⟩
  have hu : u ^ 2 = -1 := Units.ext hx
  rw [← hu, map_pow, sq]

private theorem reduction_neg_one {M N : ℕ} (d : M ∣ N) :
    ZMod.unitsMap d (-1) = -1 := by
  apply Units.ext
  change ZMod.castHom d (ZMod M) (-1) = -1
  rw [map_neg, map_one]

/-- Every even quadratic Dirichlet character at an odd level with at most
one distinct inert prime divisor is realized by the square root of a rational
modular unit with vanishing binary Euler pattern, up to the level-two sign. -/
theorem quadraticUnit_of_single_inert {N : ℕ} (np : 0 < N) (odd : Odd N)
    (unique : AtMostOneInertPrime N) (χ : (ZMod N)ˣ →* towerˣ)
    (even : χ (-1) = 1) (sq : ∀ t, χ t ^ 2 = 1) : HasQuadraticUnit np χ := by
  revert np odd unique χ
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro np _ _ χ _ _
    have tr : χ = 1 := by
      ext t
      rw [show t = 1 from Subsingleton.elim _ _, map_one, map_one]
    rw [tr]
    exact quadraticUnit_one np
  | prime_pow p n prime pos =>
    intro np odd _ χ even sq
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have dvd := dvd_pow_self p (Nat.succ_ne_zero a)
    have po := odd.of_dvd_nat dvd
    by_cases inert : p % 4 = 3
    · let : Fact p.Prime := ⟨prime⟩
      let := ZMod.isCyclic_units_of_prime_pow p prime (by omega) (a + 1)
      rw [trivial_even_quadratic_of_cyclic (no_root_neg_one_of_inert dvd inert) χ even sq]
      exact quadraticUnit_one np
    · have split : p % 4 = 1 := by obtain ⟨k, hk⟩ := po; omega
      exact quadraticUnit_split_prime_power prime split a χ sq
  | coprime a b ha hb cop ia ib =>
    intro np odd unique χ even sq
    let da := dvd_mul_right a b
    let db := dvd_mul_left b a
    have ap : 0 < a := by omega
    have bp : 0 < b := by omega
    obtain ⟨χa, χb, sa, sb, factor⟩ := quadratic_character_coprime cop χ sq
    have center : χa (-1) * χb (-1) = 1 := by
      simpa only [factor, MonoidHom.mul_apply, MonoidHom.comp_apply, reduction_neg_one] using even
    have both : χa (-1) = 1 ∧ χb (-1) = 1 := by
      by_cases ha' : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p % 4 = 3
      · obtain ⟨p, pp, pa, pi⟩ := ha'
        have clear (q : ℕ) (qp : q.Prime) (qb : q ∣ b) : q % 4 ≠ 3 := by
          intro qi
          have eqn : p = q := unique ⟨pp, pa.trans da, pi⟩ ⟨qp, qb.trans db, qi⟩
          exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt pa (eqn ▸ qb) cop
        have eb := even_character_of_split_level bp (odd.of_dvd_nat db) clear χb sb
        exact ⟨by simpa only [eb, mul_one] using center, eb⟩
      · have ea := even_character_of_split_level ap (odd.of_dvd_nat da)
          (fun p pp pa pi ↦ ha' ⟨p, pp, pa, pi⟩) χa sa
        exact ⟨ea, by simpa only [ea, one_mul] using center⟩
    rw [factor]
    exact quadraticUnit_mul
      (quadraticUnit_pull ap np da (ia ap (odd.of_dvd_nat da) (unique.of_dvd da) χa both.1 sa))
      (quadraticUnit_pull bp np db (ib bp (odd.of_dvd_nat db) (unique.of_dvd db) χb both.2 sb))

end OggCES.J0.DyadicCharacter

