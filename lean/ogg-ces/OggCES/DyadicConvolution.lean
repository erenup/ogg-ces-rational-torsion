module

public import OggCES.ConvolutionCongruence
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# Torsion in the dyadic reduction kernel

For a coalgebra functional congruent to the identity modulo two, squaring puts
it in the filtration modulo four. That deeper subgroup has no torsion over an
unramified dyadic local domain. This is the filtration argument in (FG) of
the manuscript's section on the Hecke relation at two.
-/

@[expose] public section
namespace OggCES.ConvolutionCongruence

open WithConv

variable {R C B : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [CommRing B] [Algebra R B]

private theorem square_sub_one {x : WithConv (C →ₗ[R] B)} :
    x ^ 2 - 1 = (x - 1) * (x - 1) + 2 • (x - 1) := by
  rw [two_nsmul]
  noncomm_ring

/-- Squaring a functional congruent to one modulo two gives one modulo four. -/
theorem square_congruent_four {x : WithConv (C →ₗ[R] B)}
    (hx : InIdeal (Ideal.span {(2 : B)}) (x - 1)) :
    InIdeal (Ideal.span {(2 : B)} ^ 2) (x ^ 2 - 1) := by
  let I : Ideal B := Ideal.span {2}
  have h₂ : (2 : B) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [square_sub_one, pow_two]
  apply (hx.mul hx).add
  intro a
  change (2 : ℕ) • (x - 1) a ∈ I * I
  rw [nsmul_eq_mul]
  exact Ideal.mul_mem_mul h₂ (hx a)

variable [IsDomain B]

private theorem depth_succ_of_square_eq_one {k : ℕ} (hk : 2 ≤ k)
    (nz : (2 : B) ≠ 0) {x : WithConv (C →ₗ[R] B)} (hpow : x ^ 2 = 1)
    (hx : InIdeal (Ideal.span {(2 : B)} ^ k) (x - 1)) :
    InIdeal (Ideal.span {(2 : B)} ^ (k + 1)) (x - 1) := by
  let I : Ideal B := Ideal.span {2}
  have hprod := hx.mul hx
  rw [← pow_add] at hprod
  have hdeep := hprod.mono (Ideal.pow_le_pow_right (by omega : k + 2 ≤ k + k))
  have hsum : (x - 1) * (x - 1) + 2 • (x - 1) = 0 := by
    rw [← square_sub_one, hpow, sub_self]
  intro a
  have hneg : (2 : B) * (x - 1) a = -((x - 1) * (x - 1)) a := by
    apply eq_neg_of_add_eq_zero_left
    have eqn := congrArg (fun t : WithConv (C →ₗ[R] B) ↦ t a) hsum
    change ((x - 1) * (x - 1)) a + (2 : ℕ) • (x - 1) a = 0 at eqn
    simpa only [nsmul_eq_mul, Nat.cast_ofNat, add_comm] using eqn
  have h : (2 : B) * (x - 1) a ∈ I ^ (k + 2) := hneg ▸ (I ^ (k + 2)).neg_mem (hdeep a)
  change (2 : B) * (x - 1) a ∈ Ideal.span {(2 : B)} ^ (k + 2) at h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  rwa [pow_succ', mul_dvd_mul_iff_left nz] at h

private theorem eq_one_at_depth_two (nz : (2 : B) ≠ 0)
    (sep : (⨅ k : ℕ, Ideal.span {(2 : B)} ^ k) = ⊥)
    {x : WithConv (C →ₗ[R] B)} (hx : InIdeal (Ideal.span {(2 : B)} ^ 2) (x - 1))
    (hpow : x ^ 2 = 1) : x = 1 := by
  have allDepth (k : ℕ) : InIdeal (Ideal.span {(2 : B)} ^ (k + 2)) (x - 1) := by
    induction k with
    | zero => exact hx
    | succ k ih => exact depth_succ_of_square_eq_one (by omega) nz hpow ih
  apply sub_eq_zero.mp
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  change (x - 1) a = 0
  apply Ideal.mem_bot.mp
  rw [← sep, Ideal.mem_iInf]
  intro k
  exact (allDepth k).mono (Ideal.pow_le_pow_right (by omega : k ≤ k + 2)) a

/-- The second congruence subgroup has trivial torsion when odd primes are units. -/
theorem eq_one_of_torsion_mod_four (nz : (2 : B) ≠ 0)
    (sep : (⨅ k : ℕ, Ideal.span {(2 : B)} ^ k) = ⊥)
    (units : ∀ q : ℕ, q.Prime → q ≠ 2 → IsUnit (q : B)) (n : ℕ) :
    0 < n → ∀ x : WithConv (C →ₗ[R] B),
      InIdeal (Ideal.span {(2 : B)} ^ 2) (x - 1) → x ^ n = 1 → x = 1 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    intro _ x hx hpow
    by_cases he : q = 2
    · subst q
      exact eq_one_at_depth_two nz sep hx hpow
    · have hfirst := hx.mono (Ideal.pow_le_pow_right (by decide : 1 ≤ 2))
      rw [pow_one] at hfirst
      exact eq_one_of_torsion sep hfirst hpow (units q hq he)
  | mul a b ia ib =>
    intro hp x hx hpow
    have ha : 0 < a := Nat.pos_of_ne_zero fun e ↦ by simp [e] at hp
    have hb : 0 < b := Nat.pos_of_ne_zero fun e ↦ by simp [e] at hp
    apply ia ha x hx
    apply ib hb (x ^ a) (power_congruence hx a).1
    rwa [← pow_mul]

/-- Torsion in the first dyadic congruence subgroup is killed by two. -/
theorem square_eq_one_of_dyadic_torsion (nz : (2 : B) ≠ 0)
    (sep : (⨅ k : ℕ, Ideal.span {(2 : B)} ^ k) = ⊥)
    (units : ∀ q : ℕ, q.Prime → q ≠ 2 → IsUnit (q : B)) {n : ℕ} (hn : 0 < n)
    {x : WithConv (C →ₗ[R] B)} (hx : InIdeal (Ideal.span {(2 : B)}) (x - 1))
    (hpow : x ^ n = 1) : x ^ 2 = 1 := by
  apply eq_one_of_torsion_mod_four nz sep units n hn (x ^ 2) (square_congruent_four hx)
  rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]

end OggCES.ConvolutionCongruence
