import OggCES.DyadicTwistedSupportedPatterns

/-! # Matching the part of a twisted pattern away from a prime and descending the rest -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open LargePrime

/-- The lower-level induction hypothesis realizes the remaining pattern after a
weight-zero eta twist removes the exponents at indices prime to r. -/
theorem eta_pattern_of_lower {M a r : ℕ} [pr : Fact r.Prime] (mp : 0 < M) (om : Odd M)
    (odd : Odd r) (ra : ¬ r ∣ a) (e : ℕ → ZMod 2) (he : TwistedPatternAt (r*M) e) (aux : Auxiliary a e)
    (ε : ℕ → ZMod 2) (off : ∀ n, ¬r ∣ n → e n = ε (n.gcd (r*M)))
    (lower : ∀ t, TwistedPatternAt M t → Auxiliary a t → EtaPatternAt M t) : EtaPatternAt (r*M) e := by
  have np := Nat.mul_pos pr.out.pos mp
  obtain ⟨c, w, cut, _⟩ := etaTwist_deplete_away np dvd_rfl pr.out (dvd_mul_right ..) e ε off
  have eta : EtaPatternAt (r*M) (twistPattern (r*M) c) := ⟨c, w, rfl⟩
  let u := e - twistPattern (r*M) c
  have support (n : ℕ) (d : ¬r ∣ n) : u n = 0 := (cut n).trans (if_neg d)
  obtain ⟨t, ht, split⟩ := (he.sub_eta eta).descend_supported mp om odd support
  have eval (n : ℕ) : t n = e (n*r) := by
    have h := (congrFun split (n*r)).symm
    rw [patternB, if_pos (dvd_mul_left r n), Nat.mul_div_cancel _ pr.out.pos] at h
    exact h.trans ((cut (n*r)).trans (if_pos (dvd_mul_left ..)))
  have aux' : Auxiliary a t := by
    intro q qr qa
    obtain ⟨q2, sq, dep⟩ := aux q qr qa
    have ne : q ≠ r := fun eqn ↦ ra (eqn ▸ qa)
    refine ⟨q2, sq, fun n hn ↦ ?_⟩
    simpa only [patternU, eval, mul_dvd_iff_left qr pr.out ne, Nat.mul_right_comm n r q] using
      dep (n*r) (Nat.mul_pos hn pr.out.pos)
  have left : EtaPatternAt (r*M) u := by
    rw [show u = patternB r t from split]
    exact (lower t ht aux').dilate mp pr.out.pos
  simpa only [u, sub_add_cancel] using left.add eta

end OggCES.J0.DyadicCharacter

