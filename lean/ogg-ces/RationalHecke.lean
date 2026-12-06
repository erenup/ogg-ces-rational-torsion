/-
SPDX-License-Identifier: Apache-2.0

Uses the FLT dependency pinned in lakefile.toml at
6e837e75355538c7f80bab5b956861e86c4eacc2.
-/
import Theorems.Thm_ModularCurve_eq_zero_of_torsion_of_mem_specializationKernel_jZero
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure

namespace ModularCurve

set_option backward.isDefEq.respectTransparency false

private theorem primary_group_error {A : Type*} [AddCommGroup A] (p n : ℕ) (T : A →+ A) (x : A) (hx : n • x = 0) :
    n • (x - T x + p • x) = 0 := by
  have hpx : n • (p • x) = 0 := by rw [smul_comm n p, hx, smul_zero]
  rw [nsmul_add, nsmul_sub, ← map_nsmul, hx, map_zero, hpx, sub_zero, add_zero]

/-- At a good prime different from the primary prime, the Hecke operator acts
on a Galois-fixed primary torsion point of the geometric modular Jacobian by p+1. -/
theorem heckeOperatorBar_galois_fixed_primary_of_ne (N : ℕ) [NeZero N]
    (p : Nat.Primes) {ℓ : ℕ} (hℓ : ℓ.Prime) (hpN : ¬ (p : ℕ) ∣ N)
    (hne : (p : ℕ) ≠ ℓ) (x : JZero N) (k : ℕ) (hx : ℓ ^ k • x = 0)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • x = x) :
    heckeOperatorBar N p x = ((p : ℕ) + 1) • x := by
  rcases p with ⟨q, hq⟩
  obtain ⟨A, σ, hA, hσ⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q,hq⟩
  have hgood : ¬ q ∣ N * ℓ := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp ((hq.dvd_mul.mp h).resolve_left hpN))
  let T := heckeOperatorBar N ⟨q,hq⟩
  let d := x - T x + q • x
  have kill : ℓ ^ k • d = 0 := primary_group_error q (ℓ ^ k) T.toAddMonoidHom x hx
  have hd : d = 0 := by
    apply eq_zero_of_torsion_of_mem_specializationKernel_jZero N ℓ hq hgood A hA d ⟨k, kill⟩
    apply AddSubgroup.subset_closure
    right
    exact ⟨σ, hσ, x, by simp only [fixed, d, T]⟩
  calc
    T x = T x + d := by rw [hd, add_zero]
    _ = x + q • x := by dsimp [d]; abel
    _ = (q + 1) • x := by rw [add_smul, one_smul, add_comm]

#print axioms heckeOperatorBar_galois_fixed_primary_of_ne

end ModularCurve

