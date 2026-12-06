import OggCES.GammaZeroAtkinLehnerFactors
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/-! # Signed divisor sums for a squarefree level -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns

def primeSign (e : ℕ → Bool) (p : ℕ) : ℤ := if e p then 1 else -1
def divisorSign (e : ℕ → Bool) (d : ℕ) : ℤ := ∏ p ∈ d.primeFactors, primeSign e p

theorem primeSign_square (e : ℕ → Bool) (p : ℕ) : primeSign e p * primeSign e p = 1 := by
  cases h : e p <;> simp [primeSign, h]

private theorem squarefree_divisor_sum {N : ℕ} (level : Squarefree N) (f : ℕ → ℤ) :
    (∑ d ∈ N.divisors, ∏ p ∈ d.primeFactors, f p) = ∏ p ∈ N.primeFactors, (1+f p) := by
  classical
  rw [Finset.prod_one_add, ← Nat.divisors_filter_squarefree_of_squarefree level,
    Nat.sum_divisors_filter_squarefree level.ne_zero, Nat.factors_eq]
  change (∑ t ∈ N.primeFactors.powerset, ∏ p ∈ t.val.prod.primeFactors, f p) = _
  apply Finset.sum_congr rfl
  intro t ht
  have prime (p) (hp : p ∈ t) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  rw [t.prod_val, Function.id_def, Nat.primeFactors_prod prime]

variable (N : ℕ) [NeZero N]

omit [NeZero N] in
theorem divisorDvd (d : N.divisors) : (d : ℕ) ∣ N := (Nat.mem_divisors.mp d.property).1

def toggleDivisor (p : exactPrimes N) (d : N.divisors) : N.divisors :=
  ⟨toggle p d, Nat.mem_divisors.mpr ⟨toggle_dvd (exactPrime_spec p).1 (exactPrime_spec p).2.1 (divisorDvd N d), NeZero.ne N⟩⟩

omit [NeZero N] in
private theorem free_after_dividing (p : exactPrimes N) (d : N.divisors) (pd : (p : ℕ) ∣ d.val) :
    ¬(p : ℕ) ∣ (d.val / p) := by
  have lower : d.val/p ∣ N/p := Nat.dvd_of_mul_dvd_mul_right (exactPrime_spec p).1.pos (by
    simpa only [Nat.div_mul_cancel pd, Nat.div_mul_cancel (exactPrime_spec p).2.1] using divisorDvd N d)
  exact fun h => (exactPrime_spec p).2.2 (h.trans lower)

theorem toggleDivisor_twice (p : exactPrimes N) (d : N.divisors) : toggleDivisor N p (toggleDivisor N p d) = d := by
  apply Subtype.ext
  change toggle p (toggle p d) = d.val
  by_cases pd : (p : ℕ) ∣ d.val
  · simp only [toggle, if_pos pd, if_neg (free_after_dividing N p d pd), Nat.div_mul_cancel pd]
  · simp only [toggle, if_neg pd, if_pos (dvd_mul_left p.val d.val), Nat.mul_div_cancel _ (exactPrime_spec p).1.pos]

def toggleDivisorEquiv (p : exactPrimes N) : N.divisors ≃ N.divisors :=
  ⟨toggleDivisor N p, toggleDivisor N p, toggleDivisor_twice N p, toggleDivisor_twice N p⟩

private theorem divisorSign_insert (e : ℕ → Bool) {p d : ℕ} (prime : p.Prime) (nz : d ≠ 0) (free : ¬p ∣ d) :
    divisorSign e (d*p) = primeSign e p * divisorSign e d := by
  have absent : p ∉ d.primeFactors := fun h => free (Nat.dvd_of_mem_primeFactors h)
  simp only [divisorSign, Nat.primeFactors_mul nz prime.ne_zero, prime.primeFactors,
    Finset.union_singleton, Finset.prod_insert absent]

theorem divisorSign_toggle (e : ℕ → Bool) (p : exactPrimes N) (d : N.divisors) :
    divisorSign e (toggleDivisor N p d) = primeSign e p * divisorSign e d := by
  change divisorSign e (toggle p d) = _
  have nz : (d : ℕ) ≠ 0 := (Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'
  by_cases pd : (p : ℕ) ∣ d.val
  · have nonzero : d.val/p ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd pd) (Nat.pos_of_ne_zero nz)).ne'
    have insert := divisorSign_insert e (exactPrime_spec p).1 nonzero (free_after_dividing N p d pd)
    rw [Nat.div_mul_cancel pd] at insert
    rw [toggle, if_pos pd, insert, ← mul_assoc, primeSign_square, one_mul]
  · rw [toggle, if_neg pd, divisorSign_insert e (exactPrime_spec p).1 nz pd]

omit [NeZero N] in
/-- The ordinary and the d-weighted sign sums, including their integer normalizations. -/
theorem squarefree_divisor_sign_sums (level : Squarefree N) (e : ℕ → Bool) :
    (∑ d : N.divisors, divisorSign e d) = ∏ p ∈ N.primeFactors, (1+primeSign e p) ∧
    (∑ d : N.divisors, divisorSign e d * (d.val : ℤ)) = ∏ p ∈ N.primeFactors, (1+primeSign e p*(p : ℤ)) := by
  classical
  constructor
  · rw [Finset.sum_coe_sort]
    exact squarefree_divisor_sum level (primeSign e)
  · rw [Finset.sum_coe_sort N.divisors (fun d : ℕ => divisorSign e d * (d : ℤ)),
      ← squarefree_divisor_sum level (fun p => primeSign e p * (p : ℤ))]
    apply Finset.sum_congr rfl
    intro d hd
    have square := level.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    have eqn := congrArg (fun n : ℕ => (n : ℤ)) (Nat.prod_primeFactors_of_squarefree square)
    rw [Nat.cast_prod] at eqn
    rw [← eqn, Finset.prod_mul_distrib]
    rfl

end OggCES.J0.AtkinLehnerSigns

