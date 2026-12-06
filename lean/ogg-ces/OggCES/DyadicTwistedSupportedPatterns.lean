import OggCES.DyadicTwistedNormPatterns
import OggCES.DyadicTwistedDescent

/-! # Descent of supported binary patterns at both kinds of bad prime -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier CubicDescent DyadicCohomology LargePrime

theorem TwistedPatternAt.sub_eta {N : ℕ} {e t : ℕ → ZMod 2} (he : TwistedPatternAt N e)
    (ht : EtaPatternAt N t) : TwistedPatternAt N (e-t) := by
  obtain ⟨f, a, inside, wa, rfl⟩ := he
  obtain ⟨b, wb, rfl⟩ := ht
  exact ⟨f, a-b, inside, by simp only [Pi.sub_apply, Finset.sum_sub_distrib, wa, wb, sub_zero],
    by rw [twistPattern_sub, add_sub_assoc]⟩

theorem EtaPatternAt.add {N : ℕ} {e t : ℕ → ZMod 2} (he : EtaPatternAt N e) (ht : EtaPatternAt N t) :
    EtaPatternAt N (e+t) := by
  obtain ⟨a, wa, rfl⟩ := he
  obtain ⟨b, wb, rfl⟩ := ht
  exact ⟨a+b, by simp only [Pi.add_apply, Finset.sum_add_distrib, wa, wb, add_zero], twistPattern_add N a b⟩

theorem EtaPatternAt.dilate {M r : ℕ} (mp : 0 < M) (rp : 0 < r) {e : ℕ → ZMod 2}
    (he : EtaPatternAt M e) : EtaPatternAt (r*M) (patternB r e) := by
  obtain ⟨a, w, rfl⟩ := he
  exact eta_pattern_dilation mp rp a w

/-- On binary patterns supported on the multiples of an odd prime, first applying
the norm and then dilating recovers the original pattern, including at index zero. -/
theorem binary_supported_norm_dilate {r : ℕ} (rp : 0 < r) (odd : Odd r) (e : ℕ → ZMod 2)
    (support : ∀ n, ¬r ∣ n → e n = 0) : e = patternB r (patternU r e) := by
  funext n
  by_cases dv : r ∣ n
  · obtain ⟨m, rfl⟩ := dv
    rw [patternB, if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ rp, patternU, binary_odd_cast odd,
      one_mul, Nat.mul_comm m r]
    by_cases md : r ∣ m
    · rw [if_pos md, add_zero]
    · rw [if_neg md, support m md, add_zero]
  · rw [patternB, if_neg dv, support n dv]

/-- Step 2(c) of Proposition ind2. The field norm lowers a squared prime of the
level. At an exactly dividing prime, Lemma D2 supplies the lower twisted function. -/
theorem TwistedPatternAt.descend_supported {M r : ℕ} [pr : Fact r.Prime] (mp : 0 < M)
    (oddM : Odd M) (odd : Odd r) {e : ℕ → ZMod 2} (he : TwistedPatternAt (r*M) e)
    (support : ∀ n, ¬r ∣ n → e n = 0) :
    ∃ t : ℕ → ZMod 2, TwistedPatternAt M t ∧ e = patternB r t := by
  by_cases bad : r ∣ M
  · exact ⟨patternU r e, he.norm mp bad, binary_supported_norm_dilate pr.out.pos odd e support⟩
  · obtain ⟨f, c, inside, w, rfl⟩ := he
    obtain ⟨b, wb, h, _, ih, _, _, pat, _⟩ :=
      dyadic_twisted_descent odd mp oddM (pr.out.coprime_iff_not_dvd.mpr bad) f inside c w (fun n _ ↦ support n)
    exact ⟨_, ⟨h, b, ih, wb, rfl⟩, pat⟩

end OggCES.J0.DyadicCharacter

