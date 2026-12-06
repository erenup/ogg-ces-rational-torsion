module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-! # Realizing the exponent patterns for Γ₁

The arithmetic parts of lemmas `j1real` and `ppreal` identify the reductions
of Yang's exponent lattice. Residues are represented by arbitrary integers.
The assertions about modular functions attached to these exponents require
Yang's transformation law and are separate from this computation. -/

@[expose] public section

namespace OggCES.J1

/-- Representatives for nonzero residues up to sign at an odd level. -/
def indices (N : ℕ) : Finset ℕ := Finset.Icc 1 ((N-1)/2)

def moment (N : ℕ) (w : ℕ → ℤ) (m : ℕ → ℤ) : ℤ :=
  ∑ g ∈ indices N, w g * m g

def total (N : ℕ) (m : ℕ → ℤ) : ℤ := moment N (fun _ => 1) m

def squareMoment (N : ℕ) (m : ℕ → ℤ) : ℤ := moment N (fun g => (g : ℤ)^2) m

def YangLattice (N : ℕ) (m : ℕ → ℤ) : Prop :=
  12 ∣ total N m ∧ (N : ℤ) ∣ squareMoment N m

private def bump (m : ℕ → ℤ) (g : ℕ) (b : ℤ) (i : ℕ) := m i + if i = g then b else 0

private theorem moment_bump {N g : ℕ} (hg : g ∈ indices N) (w m : ℕ → ℤ) (b : ℤ) :
    moment N w (bump m g b) = moment N w m + w g * b := by
  simp [moment, bump, mul_add, Finset.sum_add_distrib, mul_ite, hg]

private theorem total_bump {N g : ℕ} (hg : g ∈ indices N) (m : ℕ → ℤ) (b : ℤ) :
    total N (bump m g b) = total N m + b := by
  simp [total, moment_bump hg]

private theorem square_bump {N g : ℕ} (hg : g ∈ indices N) (m : ℕ → ℤ) (b : ℤ) :
    squareMoment N (bump m g b) = squareMoment N m + (g : ℤ)^2 * b :=
  moment_bump hg _ _ _

private theorem correctCongruence (a b : ℕ) (v : ℤ) (h : (a.gcd b : ℤ) ∣ v) :
    ∃ x : ℤ, (b : ℤ) ∣ v + a * x := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨-((a.gcdA b)*k), (a.gcdB b)*k, ?_⟩
  rw [Nat.gcd_eq_gcd_ab]
  ring

private theorem coprime12 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 12 p := by
  have h2 := (Nat.coprime_primes Nat.prime_two hp).2 (show 2 ≠ p by omega)
  have h3 := (Nat.coprime_primes Nat.prime_three hp).2 (show 3 ≠ p by omega)
  exact (h2.mul_left h2).mul_left h3

/-- At prime level the unique obstruction is that gcd(ℓ,12) must divide the
sum of the residues. This is equivalent to a zero-sum condition for ℓ = 2, 3
and is automatic at primes ℓ ≥ 5. -/
theorem prime_pattern_iff {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ p) (c : ℕ → ℤ) :
    (∃ m, YangLattice p m ∧ ∀ i ∈ indices p, (ℓ : ℤ) ∣ m i - c i) ↔
    (ℓ.gcd 12 : ℤ) ∣ total p c := by
  constructor
  · rintro ⟨m, ⟨hm, _⟩, hc⟩
    have hmc : (ℓ : ℤ) ∣ total p m - total p c := by
      simpa [total, moment, Finset.sum_sub_distrib] using Finset.dvd_sum hc
    have hl : (ℓ.gcd 12 : ℤ) ∣ (ℓ : ℤ) := by exact_mod_cast Nat.gcd_dvd_left ℓ 12
    have ht : (ℓ.gcd 12 : ℤ) ∣ 12 := by exact_mod_cast Nat.gcd_dvd_right ℓ 12
    simpa using dvd_sub (dvd_trans ht hm) (dvd_trans hl hmc)
  · intro h
    have h1 : 1 ∈ indices p := by simp [indices]; omega
    obtain ⟨a, ha⟩ := correctCongruence ℓ 12 (total p c) h
    have hcop := (coprime12 hp hp5).mul_left ((Nat.coprime_primes hℓ hp).2 hne)
    obtain ⟨b, hb⟩ := correctCongruence (12*ℓ) p (squareMoment p c + ℓ*a)
      (by simp [hcop.gcd_eq_one])
    refine ⟨bump c 1 (ℓ*a + 12*ℓ*b), ⟨?_, ?_⟩, ?_⟩
    · rw [total_bump h1]
      obtain ⟨k, hk⟩ := ha
      exact ⟨k + ℓ*b, by linear_combination hk⟩
    · simpa [square_bump h1, add_assoc] using hb
    · intro i _
      by_cases hi : i = 1
      · exact ⟨a + 12*b, by simp [bump, hi]; ring⟩
      · simp [bump, hi]

/-- For every prime power p^a with a ≥ 2, all patterns on indices prime to p
lift. Changing the exponent at p repairs the total sum, then opposite changes
at 1 and 2 repair the square moment without altering that sum. -/
theorem primePower_pattern {p ℓ a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ p) (ha : 2 ≤ a) (c : ℕ → ℤ) :
    ∃ m, YangLattice (p^a) m ∧
      ∀ i ∈ indices (p^a), ¬ p ∣ i → (ℓ : ℤ) ∣ m i - c i := by
  let N := p^a
  change ∃ m, YangLattice N m ∧ ∀ i ∈ indices N, ¬ p ∣ i → (ℓ : ℤ) ∣ m i - c i
  have hpp : p^2 ≤ N := Nat.pow_le_pow_right hp.pos ha
  have hbound : p ≤ (N-1)/2 := by
    have h : 2*p+1 ≤ p^2 := by nlinarith
    omega
  have h1 : 1 ∈ indices N := by simp [indices]; omega
  have h2 : 2 ∈ indices N := by simp [indices]; omega
  have hpm : p ∈ indices N := Finset.mem_Icc.mpr ⟨hp.pos, hbound⟩
  let c' := bump c p (-(total N c))
  have hsum : total N c' = 0 := by simp [c', total_bump hpm]
  have h3 := (Nat.coprime_primes Nat.prime_three hp).2 (show 3 ≠ p by omega)
  have hcop : Nat.Coprime (3*ℓ) N :=
    (h3.mul_left ((Nat.coprime_primes hℓ hp).2 hne)).pow_right a
  obtain ⟨x, hx⟩ := correctCongruence (3*ℓ) N (squareMoment N c') (by simp [hcop.gcd_eq_one])
  refine ⟨bump (bump c' 1 (-(ℓ*x))) 2 (ℓ*x), ⟨?_, ?_⟩, ?_⟩
  · simp [total_bump h1, total_bump h2, hsum]
  · obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    simp only [square_bump h1, square_bump h2, Nat.cast_mul, Nat.cast_ofNat] at hk ⊢
    linear_combination hk
  · intro i _ hi
    have hip : i ≠ p := fun h => hi (h ▸ dvd_refl p)
    by_cases hi1 : i = 1
    · refine ⟨-x, ?_⟩
      simp [bump, c', hi1, show 1 ≠ p by omega]
    · by_cases hi2 : i = 2
      · exact ⟨x, by simp [bump, c', hi2, show 2 ≠ p by omega]⟩
      · simp [bump, c', hip, hi1, hi2]

end OggCES.J1
