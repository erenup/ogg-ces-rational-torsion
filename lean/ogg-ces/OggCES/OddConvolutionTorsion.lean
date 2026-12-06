module

public import OggCES.AffineGroupReduction
public import Mathlib.Data.Nat.Choose.Dvd

/-! Integral third-order approximation to convolution powers at an unramified odd prime. -/

@[expose] public section
noncomputable section

namespace OggCES.ConvolutionCongruence

open WithConv Coalgebra

variable {R C B : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [CommRing B] [Algebra R B]

/-- The exact quadratic coefficient of a convolution power at the identity. -/
theorem cubic_congruence {I : Ideal B} {x : WithConv (C →ₗ[R] B)}
    (hx : InIdeal I (x - 1)) (n : ℕ) :
    InIdeal ((I * I) * I)
      (x ^ n - 1 - n • (x - 1) - n.choose 2 • ((x-1) * (x-1))) := by
  induction n with
  | zero => simpa using (inIdeal_zero (R := R) (C := C) ((I * I) * I))
  | succ n ih =>
    have coeff : (n+1).choose 2 = n + n.choose 2 := by simpa using Nat.choose_succ_succ n 1
    have eqn : x ^ (n+1) - 1 - (n+1) • (x-1) - (n+1).choose 2 • ((x-1)*(x-1)) =
        (x ^ n - 1 - n • (x-1) - n.choose 2 • ((x-1)*(x-1))) +
        (x ^ n - 1 - n • (x-1)) * (x-1) := by
      have expn : x^n*x - 1 = (x^n-1) + (x-1) + (x^n-1)*(x-1) := by noncomm_ring
      rw [pow_succ,expn,succ_nsmul,coeff,add_nsmul]
      simp only [sub_mul,smul_mul_assoc]
      abel
    rw [eqn]
    exact ih.add ((power_congruence hx n).2.mul hx)

section Prime
variable [IsDomain B]
variable (p : ℕ) [Fact p.Prime] (hp : 2 < p) (nz : (p : B) ≠ 0)

include hp nz in
theorem improve_prime_congruence {x : WithConv (C →ₗ[R] B)} (hpow : x ^ p = 1)
    {k : ℕ} (hk : 0 < k)
    (hx : InIdeal ((Ideal.span {(p : B)}) ^ k) (x-1)) :
    InIdeal ((Ideal.span {(p : B)}) ^ (k+1)) (x-1) := by
  let I : Ideal B := Ideal.span {(p : B)}
  let d := x - 1
  change InIdeal (I ^ k) d at hx
  have he := cubic_congruence hx p
  change InIdeal (I^k * I^k * I^k) (x^p - 1 - p • d - p.choose 2 • (d*d)) at he
  rw [← pow_add,← pow_add,hpow,sub_self,zero_sub] at he
  have hc := he.mono (Ideal.pow_le_pow_right (show k+2 ≤ k+k+k by omega))
  have hd₂ := hx.mul hx
  rw [← pow_add] at hd₂
  obtain ⟨b,hb⟩ := (Fact.out : p.Prime).dvd_choose_self (k := 2) (by decide) hp
  intro a
  have hquad : (p.choose 2 : B) * (d*d) a ∈ I^(k+2) := by
    have ht : (p : B) * ((b : B) * (d*d) a) ∈ I * I^(k+k) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        ((I^(k+k)).mul_mem_left _ (hd₂ a))
    rw [← pow_succ' I] at ht
    rw [hb,Nat.cast_mul,mul_assoc]
    exact Ideal.pow_le_pow_right (by omega : k+2 ≤ (k+k)+1) ht
  have ht : -(p : B) * d a - (p.choose 2 : B) * (d*d) a ∈ I^(k+2) := by
    have h := hc a
    change -(p • (d a)) - p.choose 2 • ((d*d) a) ∈ _ at h
    simpa only [nsmul_eq_mul,neg_mul] using h
  have hn := (I^(k+2)).add_mem ht hquad
  rw [sub_add_cancel,neg_mul] at hn
  have h : (p : B) * d a ∈ I^(k+2) := (I^(k+2)).neg_mem_iff.mp hn
  change d a ∈ Ideal.span {(p : B)} ^ (k+1)
  change (p : B) * d a ∈ Ideal.span {(p : B)} ^ (k+2) at h
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h ⊢
  rw [pow_succ',mul_dvd_mul_iff_left nz] at h
  exact h

include hp nz in
theorem eq_one_of_prime_torsion
    (hsep : (⨅ k : ℕ, (Ideal.span {(p : B)}) ^ k) = ⊥)
    {x : WithConv (C →ₗ[R] B)} (hx : InIdeal (Ideal.span {(p : B)}) (x-1))
    (hpow : x ^ p = 1) : x = 1 := by
  have h : ∀ k : ℕ, InIdeal (Ideal.span {(p : B)} ^ (k+1)) (x-1) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih => exact improve_prime_congruence p hp nz hpow (Nat.succ_pos _) ih
  apply sub_eq_zero.mp
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  change (x-1) a = 0
  apply Ideal.mem_bot.mp
  rw [← hsep,Ideal.mem_iInf]
  intro k
  cases k with
  | zero => simp
  | succ k => exact h k a

end Prime

end OggCES.ConvolutionCongruence
