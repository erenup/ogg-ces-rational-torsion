import OggCES.EvenDescentTwoMain
import OggCES.EvenLevelTwoRatEig
import OggCES.DyadicTwistedPatternInduction

/-! # Proposition ind2M: twisted patterns at levels not divisible by four are eta patterns

The induction of Proposition ind2 is extended to levels `L` with `4 ∤ L`. At a new odd
prime the descent is Lemma D2 at an arbitrary lower level (with the rational
eigenfunction lemma at odd levels and at levels `2M`). When every odd prime of an even
level `L = 2L₁` is auxiliary, the Hecke relation at the good odd primes and the
depletion give the odd part of the pattern; an eta twist removes it, Lemma N2 descends
the rest to the odd level `L₁`, and the odd-level statement applies. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CubicDescent IntegralFourier LargePrime PadicDisc

theorem ratEig_of_not_four {D : ℕ} (dp : 0 < D) (h : ¬ 4 ∣ D) : RatEig D := by
  rcases Nat.even_or_odd D with ⟨k, hk⟩ | odd
  · have kodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ok
      · exact absurd ⟨j, by omega⟩ h
      · exact ok
    rw [show D = 2*k by omega]
    exact ratEig_level_two_odd (by omega) kodd
  · exact ratEig_of_odd odd

/-- All-level form of `eta_pattern_of_lower`. -/
theorem eta_pattern_of_lower_all {M a r : ℕ} [pr : Fact r.Prime] (mp : 0 < M) (rat : RatEig M)
    (odd : Odd r) (ra : ¬ r ∣ a) (e : ℕ → ZMod 2) (he : TwistedPatternAt (r*M) e) (aux : Auxiliary a e)
    (ε : ℕ → ZMod 2) (off : ∀ n, ¬r ∣ n → e n = ε (n.gcd (r*M)))
    (lower : ∀ t, TwistedPatternAt M t → Auxiliary a t → EtaPatternAt M t) : EtaPatternAt (r*M) e := by
  have np := Nat.mul_pos pr.out.pos mp
  obtain ⟨c, w, cut, _⟩ := etaTwist_deplete_away np dvd_rfl pr.out (dvd_mul_right ..) e ε off
  have eta : EtaPatternAt (r*M) (twistPattern (r*M) c) := ⟨c, w, rfl⟩
  let u := e - twistPattern (r*M) c
  have support (n : ℕ) (d : ¬r ∣ n) : u n = 0 := (cut n).trans (if_neg d)
  obtain ⟨t, ht, split⟩ := (he.sub_eta eta).descend_supported_all mp odd rat support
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

/-- Lemma N2 on patterns. -/
theorem TwistedPatternAt.descend_two {L : ℕ} (lp : 0 < L) (oddL : Odd L) {e : ℕ → ZMod 2}
    (he : TwistedPatternAt (2*L) e) (support : ∀ n, ¬2 ∣ n → e n = 0) :
    ∃ t : ℕ → ZMod 2, TwistedPatternAt L t ∧ e = patternB 2 t := by
  obtain ⟨f, c, inside, w, rfl⟩ := he
  obtain ⟨b, wb, h, ih, pat⟩ := dyadic_descent_two lp oddL f inside c w support
  exact ⟨_, ⟨h, b, ih, wb, rfl⟩, pat⟩

/-- Proposition ind2 and ind2M: every auxiliary-depleted twisted pattern at a level not
divisible by four is an eta pattern. -/
theorem eta_pattern_of_auxiliary_two (M : ℕ) : ∀ a L, L = M*a → 0 < L → ¬ 4 ∣ L →
    ∀ e, TwistedPatternAt L e → Auxiliary a e → EtaPatternAt L e := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a L hL lp no4 e te aux
    have mp : 0 < M := Nat.pos_of_mul_pos_right (hL ▸ lp)
    have aodd : ¬ 2 ∣ a := fun h ↦ (aux 2 Nat.prime_two h).1 rfl
    by_cases newPrime : ∃ r, r.Prime ∧ r ∣ L ∧ ¬r ∣ a ∧ r ≠ 2
    · obtain ⟨r, pr, rl, ra, r2⟩ := newPrime
      let _ : Fact r.Prime := ⟨pr⟩
      have ro : Odd r := pr.odd_of_ne_two r2
      have rm : r ∣ M := (pr.dvd_mul.mp (hL ▸ rl)).resolve_right ra
      have lt := Nat.div_lt_self mp pr.one_lt
      have highaux : Auxiliary (r^2*a) (depletion r e) := by
        intro q qr qd
        rcases qr.dvd_mul.mp qd with rq | qa
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq qr pr).mp (qr.dvd_of_dvd_pow rq)
          exact ⟨r2, dvd_mul_right .., fun n _ ↦ congrFun (patternU_depletion e qr.pos (cast_ne_zero_of_prime qr r2)) n⟩
        · obtain ⟨q2, qsq, qtd⟩ := aux q qr qa
          exact ⟨q2, dvd_mul_of_dvd_right qsq _, depleted_depletion qr pr (fun h ↦ ra (h ▸ qa)) r2 e qtd⟩
      have highlevel : r*L = (M/r)*(r^2*a) := by
        calc
          _ = r*((M/r)*r*a) := by rw [Nat.div_mul_cancel rm, hL]
          _ = _ := by ring
      have highpos := Nat.mul_pos pr.pos lp
      have high4 : ¬ 4 ∣ r*L := by
        intro h4
        apply no4
        have c4 : Nat.Coprime 4 r := (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ro))
        exact c4.dvd_of_dvd_mul_left h4
      have high := ih (M/r) lt _ _ highlevel highpos high4 _ (te.deplete lp ro rl) highaux
      obtain ⟨ε, _, shape⟩ := (etaTwist_pattern_iff highpos _).mp high
      have off (n) (rn : ¬r ∣ n) : e n = ε (n.gcd L) := by
        simpa only [depletion_of_not_dvd e rn, (pr.coprime_iff_not_dvd.mpr rn).gcd_mul_left_cancel_right L]
          using shape n
      obtain ⟨D, rfl⟩ := rl
      have dp : 0 < D := Nat.pos_of_mul_pos_left lp
      have d4 : ¬ 4 ∣ D := fun h ↦ no4 (h.trans (dvd_mul_left D r))
      have lowerlevel : D = (M/r)*a := by
        apply Nat.eq_of_mul_eq_mul_left pr.pos
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' rm, hL]
      exact eta_pattern_of_lower_all dp (ratEig_of_not_four dp d4) ro ra e te aux ε off
        (ih (M/r) lt a D lowerlevel dp d4)
    · push Not at newPrime
      have al : a ∣ L := hL ▸ dvd_mul_left ..
      have full (p : ℕ) (pr : p.Prime) (pd : p ∣ L) (p2 : p ≠ 2) : p^2 ∣ L ∧ Depleted p e := by
        have pa : p ∣ a := by
          by_contra h
          exact p2 (newPrime p pr pd h)
        have data := aux p pr pa
        exact ⟨data.2.1.trans al, data.2.2⟩
      rcases Nat.even_or_odd L with ⟨L₁', hL₁'⟩ | odd
      · -- `L = 2L₁` with `L₁` odd
        obtain ⟨L₁, rfl⟩ : ∃ L₁, L = 2*L₁ := ⟨L₁', by omega⟩
        have l1p : 0 < L₁ := by omega
        have odd1 : Odd L₁ := by
          rcases Nat.even_or_odd L₁ with ⟨j, hj⟩ | ok
          · exact absurd ⟨j, by omega⟩ no4
          · exact ok
        obtain ⟨f, c, inside, w, he⟩ := te
        -- the pattern at odd indices
        have off (n : ℕ) (hn : ¬ 2 ∣ n) : e n = e (n.gcd (2*L₁)) := by
          rcases n.eq_zero_or_pos with rfl | npos
          · exact absurd (dvd_zero 2) hn
          apply gcd_of_depleted_factors e npos
          · intro s sp good m _
            rw [he]
            exact twisted_even_interior_good_prime lp f inside c w sp good m
          · intro q qr qn qd
            have q2 : q ≠ 2 := fun h ↦ hn (h ▸ qn)
            obtain ⟨sq, dep⟩ := full q qr qd q2
            exact ⟨q2, sq, dep⟩
        obtain ⟨c₀, w₀, cut, dep⟩ :=
          etaTwist_deplete_away lp dvd_rfl Nat.prime_two (dvd_mul_right 2 L₁) e e off
        have eta : EtaPatternAt (2*L₁) (twistPattern (2*L₁) c₀) := ⟨c₀, w₀, rfl⟩
        let u := e - twistPattern (2*L₁) c₀
        have te' : TwistedPatternAt (2*L₁) e := ⟨f, c, inside, w, he⟩
        have support (n : ℕ) (d : ¬2 ∣ n) : u n = 0 := (cut n).trans (if_neg d)
        obtain ⟨t, ht, split⟩ := (te'.sub_eta eta).descend_two l1p odd1 support
        have eval (n : ℕ) : t n = u (n*2) := by
          have h := (congrFun split (n*2)).symm
          rw [patternB, if_pos (dvd_mul_left 2 n), Nat.mul_div_cancel _ two_pos] at h
          exact h
        have zero0 : e 0 = 0 := by rw [he]; rfl
        have auxu : Auxiliary a u := by
          intro q qr qa
          obtain ⟨q2, sq, depq⟩ := aux q qr qa
          refine ⟨q2, sq, fun n hn ↦ ?_⟩
          have full_dep : patternU q e = 0 := by
            funext m
            rcases m.eq_zero_or_pos with rfl | hm
            · simp [patternU, zero0]
            · exact depq m hm
          exact congrFun (dep q (fun h ↦ q2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qr).mp h).symm)
            full_dep) n
        have aux' : Auxiliary a t := by
          intro q qr qa
          obtain ⟨q2, sq, depu⟩ := auxu q qr qa
          refine ⟨q2, sq, fun n hn ↦ ?_⟩
          have ne : q ≠ 2 := q2
          simpa only [patternU, eval, mul_dvd_iff_left qr Nat.prime_two ne, Nat.mul_right_comm n 2 q] using
            depu (n*2) (Nat.mul_pos hn two_pos)
        have m2 : 2 ∣ M := by
          have : 2 ∣ M * a := hL ▸ dvd_mul_right 2 L₁
          exact (Nat.prime_two.dvd_mul.mp this).resolve_right aodd
        have lt := Nat.div_lt_self mp (by decide : 1 < 2)
        have lowerlevel : L₁ = (M/2)*a := by
          apply Nat.eq_of_mul_eq_mul_left two_pos
          rw [← Nat.mul_assoc, Nat.mul_div_cancel' m2, hL]
        have l4 : ¬ 4 ∣ L₁ := fun h ↦ by obtain ⟨k, hk⟩ := odd1; omega
        have low := ih (M/2) lt a L₁ lowerlevel l1p l4 t ht aux'
        have left : EtaPatternAt (2*L₁) u := by
          rw [show u = patternB 2 t from split]
          exact low.dilate l1p two_pos
        simpa only [u, sub_add_cancel] using left.add eta
      · -- odd level: the existing base case
        obtain ⟨f, c, inside, w, rfl⟩ := te
        apply twisted_depleted_induction_base lp odd (fun p pr pd ↦ (full p pr pd (by
          rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd))).1) f inside c w
        intro p pr pd
        have p2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
        funext n
        rcases n.eq_zero_or_pos with rfl | hn
        · have hz : (rationalFourierPattern 2 L f + twistPattern L c) 0 = 0 := rfl
          simp only [patternU, Nat.zero_mul, hz, dvd_zero, if_true, mul_zero, add_zero, Pi.zero_apply]
        · exact (full p pr pd p2).2 n hn

/-- The ordinary assertion at every level not divisible by four. -/
theorem twisted_pattern_realized_not_four {N : ℕ} (np : 0 < N) (no4 : ¬ 4 ∣ N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧
      twistPattern N a = rationalFourierPattern 2 N f + twistPattern N c :=
  eta_pattern_of_auxiliary_two N 1 N (Nat.mul_one N).symm np no4 _ ⟨f, c, inside, w, rfl⟩
    (fun _ pr pd ↦ (pr.not_dvd_one pd).elim)

end OggCES.J0.DyadicCharacter
