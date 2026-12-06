import OggCES.DyadicEtaTwistFourier

/-! # Binary patterns of weight-zero cubed eta products

Divisor-sum inversion is carried out over the integers. Lifting the
prescribed values before inversion makes the sum of the weights exactly zero. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter

theorem twistPattern_gcd {N : ℕ} (np : 0 < N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) (n : ℕ) :
    twistPattern N c n = (∑ d ∈ (n.gcd N).divisors, c d : ℤ) := by
  cases n with
  | zero => simp [twistPattern,EulerRoot.pattern,weight]
  | succ i => rw [twistPattern_succ,etaExponent,commonDivisors _ _ np]

/-- The exact image of the binary pattern map on the manuscript's E₃(N),
including even N and the convention at index zero. -/
theorem etaTwist_pattern_iff {N : ℕ} (np : 0 < N) (e : ℕ → ZMod 2) :
    (∃ c : ℕ → ℤ, (∑ d ∈ N.divisors, c d) = 0 ∧ twistPattern N c = e) ↔
      ∃ ε : ℕ → ZMod 2, ε N = 0 ∧ ∀ n, e n = ε (n.gcd N) := by
  constructor
  · rintro ⟨c,weight,rfl⟩
    exact ⟨fun a ↦ (∑ d ∈ a.divisors, c d : ℤ),by simp [weight],twistPattern_gcd np c weight⟩
  · rintro ⟨ε,top,shape⟩
    let lift (n : ℕ) : ℤ := (ε n).val
    let c (n : ℕ) : ℤ := ∑ ab ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius ab.1 * lift ab.2
    have sum : ∀ n > 0, ∑ d ∈ n.divisors, c d = lift n :=
      ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr fun _ _ ↦ rfl
    have weight : ∑ d ∈ N.divisors, c d = 0 := by rw [sum N np]; simp [lift,top]
    refine ⟨c,weight,funext fun n ↦ ?_⟩
    rw [twistPattern_gcd np c weight,sum _ (Nat.gcd_pos_of_pos_right n np),shape]
    simp [lift]

/-- At a prime r dividing N, an arbitrary gcd pattern away from r is
realized by a weight-zero twist that is zero on the multiples of r. -/
theorem etaTwist_away {N M r : ℕ} (np : 0 < N) (level : M ∣ N) (bad : r ∣ N)
    (ε : ℕ → ZMod 2) :
    ∃ c : ℕ → ℤ, (∑ d ∈ N.divisors, c d) = 0 ∧
      ∀ n, twistPattern N c n = if r ∣ n then 0 else ε (n.gcd M) := by
  let e (n : ℕ) : ZMod 2 := if r ∣ n then 0 else ε (n.gcd M)
  have h : ∃ c : ℕ → ℤ, (∑ d ∈ N.divisors, c d) = 0 ∧ twistPattern N c = e := by
    apply (etaTwist_pattern_iff np e).mpr
    refine ⟨e,by simp [e,bad],fun n ↦ ?_⟩
    simp [e,Nat.dvd_gcd_iff,bad,Nat.gcd_assoc,Nat.gcd_eq_right level]
  obtain ⟨c,w,hc⟩ := h
  exact ⟨c,w,congrFun hc⟩

/-- Cutting a sequence to the multiples of r commutes with U at every other prime. -/
theorem patternU_cut {r s : ℕ} (rp : r.Prime) (away : ¬r ∣ s) (e : ℕ → ZMod 2) (n : ℕ) :
    patternU s (fun k ↦ if r ∣ k then e k else 0) n =
      if r ∣ n then patternU s e n else 0 := by
  have test : r ∣ n*s ↔ r ∣ n := by rw [rp.dvd_mul]; simp [away]
  by_cases h : r ∣ n <;> simp [patternU,test,h]

/-- Step 2(b) of the induction on odd levels. Dividing by this actual
eta twist removes the prime-to-r part and preserves every other depletion. -/
theorem etaTwist_deplete_away {N M r : ℕ} (np : 0 < N) (level : M ∣ N)
    (rp : r.Prime) (bad : r ∣ N) (e ε : ℕ → ZMod 2)
    (pattern : ∀ n, ¬r ∣ n → e n = ε (n.gcd M)) :
    ∃ c : ℕ → ℤ, (∑ d ∈ N.divisors, c d) = 0 ∧
      (∀ n, (e - twistPattern N c) n = if r ∣ n then e n else 0) ∧
      ∀ s, ¬r ∣ s → patternU s e = 0 → patternU s (e - twistPattern N c) = 0 := by
  obtain ⟨c,weight,hc⟩ := etaTwist_away np level bad ε
  have cut (n : ℕ) : (e-twistPattern N c) n = if r ∣ n then e n else 0 := by
    by_cases h : r ∣ n
    · simp [hc,h]
    · simp [hc,h,pattern n h]
  refine ⟨c,weight,cut,fun s away dep ↦ funext fun n ↦ ?_⟩
  rw [funext cut,patternU_cut rp away,dep]
  simp

end OggCES.J0.DyadicCharacter

