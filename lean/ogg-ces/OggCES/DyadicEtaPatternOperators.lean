import OggCES.DyadicEtaTwistPatterns

/-! # Dilation and norm on the patterns of weight-zero eta cubes -/

noncomputable section
namespace OggCES.J0.DyadicCharacter

/-- Dilation carries the patterns of weight-zero eta cubes at M to those at rM. -/
theorem eta_pattern_dilation {M r : ℕ} (mp : 0 < M) (rp : 0 < r)
    (c : ℕ → ℤ) (w : ∑ d ∈ M.divisors, c d = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ (r*M).divisors, a d) = 0 ∧ twistPattern (r*M) a = patternB r (twistPattern M c) := by
  obtain ⟨ε, top, shape⟩ := (etaTwist_pattern_iff mp _).mp ⟨c, w, rfl⟩
  apply (etaTwist_pattern_iff (Nat.mul_pos rp mp) _).mpr
  refine ⟨fun d ↦ if r ∣ d then ε (d/r) else 0, ?_, ?_⟩
  · change (if r ∣ r*M then ε (r*M/r) else 0) = 0
    rw [if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ rp, top]
  · intro n
    change patternB r (twistPattern M c) n = if r ∣ n.gcd (r*M) then ε (n.gcd (r*M)/r) else 0
    by_cases dv : r ∣ n
    · obtain ⟨k, rfl⟩ := dv
      rw [patternB, if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ rp, shape, Nat.gcd_mul_left,
        if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ rp]
    · rw [patternB, if_neg dv, if_neg (fun d : r ∣ n.gcd (r*M) ↦ dv (d.trans (Nat.gcd_dvd_left ..)))]

/-- When r divides M the norm of an eta pattern at rM is again an eta pattern, at M.
The formula accounts for both the indices prime to r and the multiples of r. -/
theorem eta_pattern_norm {M r : ℕ} (mp : 0 < M) (pr : r.Prime) (bad : r ∣ M)
    (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ M.divisors, a d) = 0 ∧ twistPattern M a = patternU r (twistPattern (r*M) c) := by
  obtain ⟨ε, top, shape⟩ := (etaTwist_pattern_iff (Nat.mul_pos pr.pos mp) _).mp ⟨c, w, rfl⟩
  apply (etaTwist_pattern_iff mp _).mpr
  refine ⟨fun d ↦ (r : ZMod 2)*ε (r*d) + if r ∣ d then 0 else ε d, ?_, ?_⟩
  · change (r : ZMod 2)*ε (r*M) + (if r ∣ M then 0 else ε M) = 0
    rw [top, if_pos bad, mul_zero, add_zero]
  · intro n
    change patternU r (twistPattern (r*M) c) n = (r : ZMod 2)*ε (r*n.gcd M) + (if r ∣ n.gcd M then 0 else ε (n.gcd M))
    rw [patternU, shape (n*r), Nat.mul_comm n r, Nat.gcd_mul_left]
    by_cases d : r ∣ n
    · rw [if_pos d, if_pos (Nat.dvd_gcd d bad)]
    · rw [if_neg d, if_neg (fun h : r ∣ n.gcd M ↦ d (h.trans (Nat.gcd_dvd_left ..))), shape,
        (pr.coprime_iff_not_dvd.mpr d).gcd_mul_left_cancel_right M]

/-- Passing to a multiple of the level preserves the pattern. -/
theorem eta_pattern_inclusion {M N : ℕ} (mp : 0 < M) (np : 0 < N) (lev : M ∣ N)
    (c : ℕ → ℤ) (w : ∑ d ∈ M.divisors, c d = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ twistPattern N a = twistPattern M c := by
  obtain ⟨ε, top, shape⟩ := (etaTwist_pattern_iff mp _).mp ⟨c, w, rfl⟩
  apply (etaTwist_pattern_iff np _).mpr
  refine ⟨fun d ↦ ε (d.gcd M), ?_, ?_⟩
  · change ε (N.gcd M) = 0
    rwa [Nat.gcd_eq_right lev]
  · intro n
    change twistPattern M c n = ε ((n.gcd N).gcd M)
    rw [shape, Nat.gcd_assoc, Nat.gcd_eq_right lev]

end OggCES.J0.DyadicCharacter

