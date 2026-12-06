import Theorems.Thm_ModularCurve_atkinLehnerInvolutionFull_apply_apply

/-! # Commuting partial Atkin–Lehner involutions on the rational function field of X₀(N) -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open ModularCurve

/-- Primes which divide the level exactly once. -/
def exactPrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => ¬p ∣ N / p)

theorem exactPrime_spec {N : ℕ} (p : exactPrimes N) :
    (p : ℕ).Prime ∧ (p : ℕ) ∣ N ∧ ¬(p : ℕ) ∣ N / p := by
  obtain ⟨mem, exact⟩ := Finset.mem_filter.mp p.property
  exact ⟨Nat.prime_of_mem_primeFactors mem, Nat.dvd_of_mem_primeFactors mem, exact⟩

/-- On the coordinates j(dz), Wₚ removes p if present and inserts it otherwise. -/
def toggle (p d : ℕ) : ℕ := if p ∣ d then d / p else d * p

theorem toggle_dvd {N d p : ℕ} (prime : p.Prime) (pn : p ∣ N) (dn : d ∣ N) :
    toggle p d ∣ N := by
  by_cases pd : p ∣ d
  · simpa only [toggle, if_pos pd] using (Nat.div_dvd_of_dvd pd).trans dn
  · simpa only [toggle, if_neg pd] using
      (prime.coprime_iff_not_dvd.mpr pd).symm.mul_dvd_of_dvd_of_dvd dn pn

private theorem dvd_toggle_other {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    p ∣ toggle q d ↔ p ∣ d := by
  have nd : ¬p ∣ q := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  by_cases qd : q ∣ d
  · rw [toggle, if_pos qd]
    refine ⟨fun h => h.trans (Nat.div_dvd_of_dvd qd), fun h => ?_⟩
    have prod : p ∣ (d/q)*q := (Nat.div_mul_cancel qd).symm ▸ h
    exact (hp.dvd_mul.mp prod).resolve_right nd
  · simp [toggle, qd, hp.dvd_mul, nd]

theorem toggle_commute {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d : ℕ) :
    toggle p (toggle q d) = toggle q (toggle p d) := by
  by_cases ne : p = q
  · subst q; rfl
  change (if p ∣ toggle q d then _ else _) = (if q ∣ toggle p d then _ else _)
  simp only [dvd_toggle_other hp hq ne, dvd_toggle_other hq hp (Ne.symm ne)]
  by_cases pd : p ∣ d <;> by_cases qd : q ∣ d
  · simp only [toggle, pd, qd, if_true, Nat.div_div_eq_div_mul, Nat.mul_comm q p]
  · simp only [toggle, pd, qd, if_true, if_false]
    rw [Nat.mul_comm d q, Nat.mul_div_assoc q pd, Nat.mul_comm]
  · simp only [toggle, pd, qd, if_true, if_false]
    rw [Nat.mul_comm d p, Nat.mul_div_assoc p qd, Nat.mul_comm]
  · simp only [toggle, pd, qd, if_false, Nat.mul_right_comm d]

private theorem ne_zero_of_divisor {N d : ℕ} [NeZero N] (dn : d ∣ N) : d ≠ 0 := by
  rintro rfl
  exact NeZero.ne N (zero_dvd_iff.mp dn)

def coordinate (N : ℕ) [NeZero N] {d : ℕ} (dn : d ∣ N) : modularFunctionFieldFull N :=
  let : NeZero d := ⟨ne_zero_of_divisor dn⟩
  ⟨qExpand ℚ d jq, jqd_mem_full N dn⟩

private theorem coordinate_congr {N d e : ℕ} [NeZero N] (dn : d ∣ N) (en : e ∣ N) (eqn : d = e) :
    coordinate N dn = coordinate N en := by subst e; rfl

private def atLevel (M p N : ℕ) [NeZero p] (level : M*p=N) :
    modularFunctionFieldFull N ≃ₐ[ℚ] modularFunctionFieldFull N :=
  level ▸ atkinLehnerInvolutionFull M p

private theorem atLevel_coordinate {M p N d : ℕ} [NeZero M] [NeZero N] [Fact p.Prime]
    (level : M*p=N) (away : ¬p ∣ M) (dn : d ∣ N) :
    atLevel M p N level (coordinate N dn) =
      coordinate N (toggle_dvd Fact.out (level ▸ dvd_mul_left p M) dn) := by
  subst N
  have prime : p.Prime := Fact.out
  have spec := isAtkinLehnerAutFull_atkinLehnerInvolutionFull M p
    (exists_isAtkinLehnerAutFull_of_prime_of_not_dvd M p prime away)
  by_cases pd : p ∣ d
  · obtain ⟨e, rfl⟩ : ∃ e, d = e*p := ⟨d/p, (Nat.div_mul_cancel pd).symm⟩
    have em : e ∣ M := Nat.dvd_of_mul_dvd_mul_right prime.pos dn
    let : NeZero e := ⟨ne_zero_of_divisor em⟩
    apply (spec e inferInstance em).2.trans
    apply coordinate_congr (Dvd.dvd.mul_right em p)
    simp [toggle, dvd_mul_left p e, Nat.mul_div_cancel _ prime.pos]
  · have dm : d ∣ M := (prime.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_right dn
    let : NeZero d := ⟨ne_zero_of_divisor dm⟩
    apply (spec d inferInstance dm).1.trans
    apply coordinate_congr (Nat.mul_dvd_mul_right dm p)
    simp [toggle, pd]

variable (N : ℕ) [NeZero N]

/-- The actual rational-function-field involution at p exactly dividing N. -/
def fieldInvolution (p : exactPrimes N) : modularFunctionFieldFull N ≃ₐ[ℚ] modularFunctionFieldFull N :=
  let : NeZero (p : ℕ) := ⟨(exactPrime_spec p).1.ne_zero⟩
  atLevel (N/p) p N (Nat.div_mul_cancel (exactPrime_spec p).2.1)

theorem field_coordinate (p : exactPrimes N) {d : ℕ} (dn : d ∣ N) :
    fieldInvolution N p (coordinate N dn) =
      coordinate N (toggle_dvd (exactPrime_spec p).1 (exactPrime_spec p).2.1 dn) := by
  let : Fact (p : ℕ).Prime := ⟨(exactPrime_spec p).1⟩
  let : NeZero (N / (p : ℕ)) := ⟨ne_zero_of_divisor (Nat.div_dvd_of_dvd (exactPrime_spec p).2.1)⟩
  exact atLevel_coordinate (Nat.div_mul_cancel (exactPrime_spec p).2.1) (exactPrime_spec p).2.2 dn

private theorem atLevel_square {M p N : ℕ} [NeZero M] [Fact p.Prime] (level : M*p=N)
    (away : ¬p ∣ M) : atLevel M p N level * atLevel M p N level = 1 := by
  subst N
  exact AlgEquiv.ext (atkinLehnerInvolutionFull_apply_apply M p away)

theorem fieldInvolution_square (p : exactPrimes N) : fieldInvolution N p * fieldInvolution N p = 1 := by
  let : Fact (p : ℕ).Prime := ⟨(exactPrime_spec p).1⟩
  let : NeZero (N / (p : ℕ)) := ⟨ne_zero_of_divisor (Nat.div_dvd_of_dvd (exactPrime_spec p).2.1)⟩
  exact atLevel_square (Nat.div_mul_cancel (exactPrime_spec p).2.1) (exactPrime_spec p).2.2

/-- Distinct partial involutions commute on the whole function field. -/
theorem fieldInvolution_commute (p q : exactPrimes N) : Commute (fieldInvolution N p) (fieldInvolution N q) := by
  have eqn : (fieldInvolution N p).toAlgHom.comp (fieldInvolution N q).toAlgHom =
      (fieldInvolution N q).toAlgHom.comp (fieldInvolution N p).toAlgHom := by
    apply modularFunctionFieldFull_algHom_ext
    intro d _ dn
    change fieldInvolution N p (fieldInvolution N q (coordinate N dn)) =
      fieldInvolution N q (fieldInvolution N p (coordinate N dn))
    rw [field_coordinate, field_coordinate, field_coordinate, field_coordinate]
    exact coordinate_congr _ _ (toggle_commute (exactPrime_spec p).1 (exactPrime_spec q).1 d)
  exact AlgEquiv.ext (AlgHom.congr_fun eqn)

end OggCES.J0.AtkinLehnerSigns

