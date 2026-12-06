import OggCES.GammaOneOddOrderAtTwo
import OggCES.GammaOneCuspidalSeventeenNineteen
import OggCES.GammaOnePrimeGenus
import OggCES.GammaOnePrimeGlobalAssembly
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # The full rational torsion on J₁(17) and J₁(19) -/

noncomputable section
namespace OggCES.J1.Cuspidal
open ModularCurve AlgebraicCurve GoodReduction OggCES.WeilTwo

/-- Cauchy’s theorem transfers every odd prime divisor of a finite subgroup order to the common bound. -/
theorem prime_dvd_odd_order_bound_of_subgroup {G : Type*} [AddCommGroup G] {C : AddSubgroup G} [Finite C]
    {q b : ℕ} (prime : q.Prime) (odd : ¬2 ∣ q) (div : q ∣ Nat.card C)
    (bound : ∀ (x : G) (m : ℕ), ¬2 ∣ m → m • x = 0 → addOrderOf x ∣ b) : q ∣ b := by
  let : Fact q.Prime := ⟨prime⟩
  obtain ⟨z, order⟩ := exists_prime_addOrderOf_dvd_card' q div
  have e : addOrderOf (z : G) = q := (AddSubgroup.addOrderOf_coe z).trans order
  have kill : q • (z : G) = 0 := e ▸ addOrderOf_nsmul_eq_zero (z : G)
  exact e ▸ bound (z : G) q odd kill

/-- A common multiple of odd torsion orders excludes an odd primary component if it is prime to it. -/
theorem primary_eq_bot_of_odd_order_bound {G : Type*} [AddCommGroup G] {p b : ℕ}
    (prime : p.Prime) (odd : ¬2 ∣ p) (away : ¬p ∣ b)
    (bound : ∀ (x : G) (m : ℕ), ¬2 ∣ m → m • x = 0 → addOrderOf x ∣ b) :
    AddCommGroup.primaryComponent G p = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨k, hk⟩
  have div := bound x (p^k) (fun h => odd (Nat.prime_two.dvd_of_dvd_pow h)) hk
  have one := Nat.eq_one_of_dvd_coprimes ((prime.coprime_iff_not_dvd.mpr away).pow_left k)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk) div
  exact AddMonoid.addOrderOf_eq_one_iff.mp one

/-- The order 73 in the cuspidal subgroup is incompatible with additional
rational 17-primary torsion under the four-moment good-reduction bound. -/
theorem seventeen_primary_at_seventeen : AddCommGroup.primaryComponent (rationalJOne 17) 17 = ⊥ := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨b, pos, upper, bound⟩ := exists_common_odd_order_at_two 17 (by decide)
  have formula := prime_genus_formula 17 (by decide)
  have genus : genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar 17) = 5 := by omega
  rw [genus] at upper
  have small : b < 1241 := by exact_mod_cast upper.trans_lt genus_five_bound
  have card : Nat.card (rationalCuspidalClasses 17) = 584 :=
    (Nat.card_congr At17.rationalCuspidalEquiv.toEquiv).trans (Nat.card_zmod _)
  have : Finite (rationalCuspidalClasses 17) := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have q : 73 ∣ b := prime_dvd_odd_order_bound_of_subgroup (C := rationalCuspidalClasses 17) (by decide : Nat.Prime 73)
    (by decide) (by rw [card]; decide) bound
  apply primary_eq_bot_of_odd_order_bound (by decide : Nat.Prime 17) (by decide) _ bound
  intro d
  have multi := (by decide : Nat.Coprime 17 73).mul_dvd_of_dvd_of_dvd d q
  exact (Nat.le_of_dvd pos multi).not_gt small

/-- Orders 3 and 487 in the cuspidal subgroup exclude extra 19-primary
torsion in the genus-seven Jacobian. -/
theorem nineteen_primary_at_nineteen : AddCommGroup.primaryComponent (rationalJOne 19) 19 = ⊥ := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨b, pos, upper, bound⟩ := exists_common_odd_order_at_two 19 (by decide)
  have formula := prime_genus_formula 19 (by decide)
  have genus : genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar 19) = 7 := by omega
  rw [genus] at upper
  have small : b < 27759 := by exact_mod_cast upper.trans_lt genus_seven_bound
  have card : Nat.card (rationalCuspidalClasses 19) = 4383 :=
    (Nat.card_congr At19.rationalCuspidalEquiv.toEquiv).trans (Nat.card_zmod _)
  have : Finite (rationalCuspidalClasses 19) := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have q : 487 ∣ b := prime_dvd_odd_order_bound_of_subgroup (C := rationalCuspidalClasses 19) (by norm_num : Nat.Prime 487)
    (by decide) (by rw [card]; decide) bound
  have three : 3 ∣ b := prime_dvd_odd_order_bound_of_subgroup (C := rationalCuspidalClasses 19) Nat.prime_three
    (by decide) (by rw [card]; decide) bound
  apply primary_eq_bot_of_odd_order_bound (by decide : Nat.Prime 19) (by decide) _ bound
  intro d
  have multi := (by decide : Nat.Coprime 19 (3*487)).mul_dvd_of_dvd_of_dvd d
    ((by decide : Nat.Coprime 3 487).mul_dvd_of_dvd_of_dvd three q)
  exact (Nat.le_of_dvd pos multi).not_gt small

theorem theoremB_seventeen : AddCommGroup.torsion (rationalJOne 17) = rationalCuspDifferences 17 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply (theoremB_iff_level_primary (by decide : 5 ≤ 17)).mpr
  rw [seventeen_primary_at_seventeen]
  exact bot_le

theorem theoremB_nineteen : AddCommGroup.torsion (rationalJOne 19) = rationalCuspDifferences 19 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply (theoremB_iff_level_primary (by decide : 5 ≤ 19)).mpr
  rw [nineteen_primary_at_nineteen]
  exact bot_le

/-- The full rational torsion subgroup at level seventeen is cyclic of order 584. -/
def rationalTorsionSeventeenEquiv : AddCommGroup.torsion (rationalJOne 17) ≃+ ZMod 584 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [theoremB_seventeen, ← rationalCuspidalClasses_eq_differences_prime (p := 17) (by decide)]
  exact At17.rationalCuspidalEquiv

/-- The full rational torsion subgroup at level nineteen is cyclic of order 4383. -/
def rationalTorsionNineteenEquiv : AddCommGroup.torsion (rationalJOne 19) ≃+ ZMod 4383 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [theoremB_nineteen, ← rationalCuspidalClasses_eq_differences_prime (p := 19) (by decide)]
  exact At19.rationalCuspidalEquiv

end OggCES.J1.Cuspidal
