import OggCES.EvenIndexTwoDescent

/-! # Proposition ind4: twisted patterns at every level are eta patterns

The induction of Propositions ind2 and ind2M is extended to all levels (paper,
Proposition ind4). At a new odd prime the descent is Lemma D2 (with `RatEig` at every
level). When every odd prime of the level is auxiliary:
* at odd levels and at levels `2L₁`, `L₁` odd, the earlier arguments apply;
* at levels `2L₁`, `L₁` even, with an odd prime present, Lemma idx2 descends along
  `z ↦ 2z` (Case B1);
* at levels `2^j`, `j ≥ 2`, the `3`-depletion at level `9·2^j`, the Hecke relation at `3`,
  and the absence of constant patterns (Lemma noconst) conclude (Case B2).

The last input is stated here as the hypothesis `NoConstant`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CubicDescent IntegralFourier LargePrime PadicDisc

/-- Paper, Lemma noconst, at the levels `2^j`, `j ≥ 2`. -/
def NoConstant : Prop :=
  ∀ L : ℕ, (∃ j, 2 ≤ j ∧ L = 2^j) → ∀ e : ℕ → ZMod 2, TwistedPatternAt L e → (∀ n > 0, e n = 1) → False

theorem TwistedPatternAt.raise {N N' : ℕ} (np : 0 < N) (n'p : 0 < N') (lev : N ∣ N') {e : ℕ → ZMod 2}
    (he : TwistedPatternAt N e) : TwistedPatternAt N' e := by
  obtain ⟨f, c, inside, w, rfl⟩ := he
  obtain ⟨insideR, _, patR⟩ := twisted_raise np n'p lev f inside c w
  exact ⟨_, _, insideR, extendExponent_weight n'p lev w, patR.symm⟩

/-- Lemma idx2 on patterns. -/
theorem TwistedPatternAt.descend_index_two {L' r : ℕ} [Fact r.Prime] (odd : r ≠ 2) (lp : 0 < L')
    (ev : 2 ∣ L') (sq : r^2 ∣ L') {e : ℕ → ZMod 2} (he : TwistedPatternAt (2*L') e)
    (support : ∀ n, ¬2 ∣ n → e n = 0) (dep : ∀ n > 0, patternU r e n = 0) :
    ∃ t : ℕ → ZMod 2, TwistedPatternAt L' t ∧ e = patternB 2 t := by
  obtain ⟨f, c, inside, w, rfl⟩ := he
  obtain ⟨b, wb, h, ih, pat⟩ :=
    dyadic_descent_index_two odd lp ev sq (ratEig_all lp) f inside c w support dep
  exact ⟨_, ⟨h, b, ih, wb, rfl⟩, pat⟩

theorem hecke_three_power {N : ℕ} (np : 0 < N) (three : ¬ 3 ∣ N) {e : ℕ → ZMod 2}
    (he : TwistedPatternAt N e) (m : ℕ) : ∀ v : ℕ, e (m * 3^v) = e m := by
  obtain ⟨f, c, inside, w, rfl⟩ := he
  intro v
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, ← mul_assoc, twisted_even_interior_good_prime np f inside c w Nat.prime_three three, ih]

/-- Propositions ind2, ind2M, ind4: every auxiliary-depleted twisted pattern is an eta pattern. -/
theorem eta_pattern_of_auxiliary_all (nc : NoConstant) (M : ℕ) : ∀ a L, L = M*a → 0 < L →
    ∀ e, TwistedPatternAt L e → Auxiliary a e → EtaPatternAt L e := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    -- levels with an odd prime
    have odd_case : ∀ a L, L = M*a → 0 < L → (∃ r, r.Prime ∧ r ∣ L ∧ r ≠ 2) →
        ∀ e, TwistedPatternAt L e → Auxiliary a e → EtaPatternAt L e := by
      intro a L hL lp oddp e te aux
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
        have high := ih (M/r) lt _ _ highlevel highpos _ (te.deplete lp ro rl) highaux
        obtain ⟨ε, _, shape⟩ := (etaTwist_pattern_iff highpos _).mp high
        have off (n) (rn : ¬r ∣ n) : e n = ε (n.gcd L) := by
          simpa only [depletion_of_not_dvd e rn, (pr.coprime_iff_not_dvd.mpr rn).gcd_mul_left_cancel_right L]
            using shape n
        obtain ⟨D, rfl⟩ := rl
        have dp : 0 < D := Nat.pos_of_mul_pos_left lp
        have lowerlevel : D = (M/r)*a := by
          apply Nat.eq_of_mul_eq_mul_left pr.pos
          rw [← Nat.mul_assoc, Nat.mul_div_cancel' rm, hL]
        exact eta_pattern_of_lower_all dp (ratEig_all dp) ro ra e te aux ε off
          (ih (M/r) lt a D lowerlevel dp)
      · push Not at newPrime
        have al : a ∣ L := hL ▸ dvd_mul_left ..
        have full (p : ℕ) (pr : p.Prime) (pd : p ∣ L) (p2 : p ≠ 2) : p^2 ∣ L ∧ Depleted p e := by
          have pa : p ∣ a := by
            by_contra h
            exact p2 (newPrime p pr pd h)
          have data := aux p pr pa
          exact ⟨data.2.1.trans al, data.2.2⟩
        rcases Nat.even_or_odd L with ⟨L₁', hL₁'⟩ | odd
        · obtain ⟨L₁, rfl⟩ : ∃ L₁, L = 2*L₁ := ⟨L₁', by omega⟩
          have l1p : 0 < L₁ := by omega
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
          have zero0 : e 0 = 0 := by rw [he]; rfl
          have fullU (q : ℕ) (qr : q.Prime) (qa : q ∣ a) : patternU q u = 0 := by
            obtain ⟨q2, _, depq⟩ := aux q qr qa
            have full_dep : patternU q e = 0 := by
              funext m
              rcases m.eq_zero_or_pos with rfl | hm
              · simp [patternU, zero0]
              · exact depq m hm
            exact dep q (fun h ↦ q2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qr).mp h).symm) full_dep
          -- the lower pattern
          obtain ⟨t, ht, split⟩ : ∃ t : ℕ → ZMod 2, TwistedPatternAt L₁ t ∧ u = patternB 2 t := by
            rcases Nat.even_or_odd L₁ with ⟨k, hk⟩ | odd1
            · -- Case B1: descent of index two at a depleted odd prime
              obtain ⟨r, pr, rL, r2⟩ := oddp
              let _ : Fact r.Prime := ⟨pr⟩
              have ra : r ∣ a := by
                by_contra h
                exact r2 (newPrime r pr rL h)
              obtain ⟨sqL, _⟩ := full r pr rL r2
              have sqL₁ : r^2 ∣ L₁ :=
                (Nat.Coprime.pow_left 2 ((Nat.coprime_primes pr Nat.prime_two).mpr r2)).dvd_of_dvd_mul_left sqL
              exact (te'.sub_eta eta).descend_index_two r2 l1p ⟨k, by omega⟩ sqL₁ support
                (fun n _ ↦ congrFun (fullU r pr ra) n)
            · exact (te'.sub_eta eta).descend_two l1p odd1 support
          have eval (n : ℕ) : t n = u (n*2) := by
            have h := (congrFun split (n*2)).symm
            rw [patternB, if_pos (dvd_mul_left 2 n), Nat.mul_div_cancel _ two_pos] at h
            exact h
          have aux' : Auxiliary a t := by
            intro q qr qa
            obtain ⟨q2, sq, _⟩ := aux q qr qa
            refine ⟨q2, sq, fun n hn ↦ ?_⟩
            have ne : q ≠ 2 := q2
            simpa only [patternU, eval, mul_dvd_iff_left qr Nat.prime_two ne, Nat.mul_right_comm n 2 q,
              Pi.zero_apply] using congrFun (fullU q qr qa) (n*2)
          have m2 : 2 ∣ M := by
            have : 2 ∣ M * a := hL ▸ dvd_mul_right 2 L₁
            exact (Nat.prime_two.dvd_mul.mp this).resolve_right aodd
          have lt := Nat.div_lt_self mp (by decide : 1 < 2)
          have lowerlevel : L₁ = (M/2)*a := by
            apply Nat.eq_of_mul_eq_mul_left two_pos
            rw [← Nat.mul_assoc, Nat.mul_div_cancel' m2, hL]
          have low := ih (M/2) lt a L₁ lowerlevel l1p t ht aux'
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
    intro a L hL lp e te aux
    by_cases oddp : ∃ r, r.Prime ∧ r ∣ L ∧ r ≠ 2
    · exact odd_case a L hL lp oddp e te aux
    · push Not at oddp
      -- `a = 1` and `L = M` is a power of two
      have a1 : a = 1 := by
        by_contra h
        have p := Nat.minFac_prime h
        have pa := Nat.minFac_dvd a
        exact (aux _ p pa).1 (oddp _ p (pa.trans (hL ▸ dvd_mul_left a M)))
      subst a1
      rw [mul_one] at hL
      subst hL
      by_cases no4 : ¬ 4 ∣ L
      · exact eta_pattern_of_auxiliary_two L 1 L (mul_one L).symm lp no4 e te aux
      push Not at no4
      have pow2 : L = 2^L.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd lp.ne' (fun {d} pd dL ↦ by
          by_contra h
          exact h (oddp d pd dL))
      set j := L.primeFactorsList.length
      have hj : 2 ≤ j := by
        by_contra h
        push Not at h
        interval_cases j <;> rw [pow2] at no4 <;> norm_num at no4
      -- Case B2: compare with the `3`-depletion at level `9 L`
      have three : ¬ 3 ∣ L := fun h ↦ by
        have := oddp 3 Nat.prime_three h
        omega
      have l3 : 0 < 3*L := by omega
      have te3 : TwistedPatternAt (3*L) e := te.raise lp l3 (dvd_mul_left L 3)
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have ted : TwistedPatternAt (3*(3*L)) (depletion 3 e) :=
        te3.deplete l3 (by decide : Odd 3) (dvd_mul_right 3 L)
      have aux9 : Auxiliary 9 (depletion 3 e) := by
        intro q qr qd
        have q3 : q = 3 := (Nat.prime_dvd_prime_iff_eq qr Nat.prime_three).mp
          (qr.dvd_of_dvd_pow (show q ∣ 3^2 from qd))
        subst q3
        exact ⟨by decide, dvd_rfl, fun n _ ↦ congrFun (patternU_depletion e (by decide)
          (cast_ne_zero_of_prime Nat.prime_three (by decide))) n⟩
      have eta9 := odd_case 9 (3*(3*L)) (by ring) (by positivity)
        ⟨3, Nat.prime_three, dvd_mul_right 3 _, by decide⟩ _ ted aux9
      obtain ⟨ε, _, shape⟩ := (etaTwist_pattern_iff (by positivity) _).mp eta9
      -- the pattern of `e` on all indices
      have zero0 : e 0 = 0 := by obtain ⟨f, c, inside, w, rfl⟩ := te; rfl
      have value (n : ℕ) (hn : 0 < n) : e n = ε (n.gcd L) := by
        obtain ⟨v, n', n3, hn'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
        have c3 : Nat.Coprime n' 3 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr n3))
        have cL : Nat.Coprime (3^v) L :=
          Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr three)
        have e1 : e n = e n' := by
          rw [hn', mul_comm]
          exact hecke_three_power lp three te n' v
        have g1 : n'.gcd (3*(3*L)) = n'.gcd L := by
          rw [Nat.Coprime.gcd_mul_left_cancel_right _ c3.symm, Nat.Coprime.gcd_mul_left_cancel_right _ c3.symm]
        have g2 : n.gcd L = n'.gcd L := by
          rw [hn', Nat.Coprime.gcd_mul_left_cancel _ cL]
        rw [e1, g2, ← g1, ← shape n', depletion_of_not_dvd e n3]
      let ε' : ℕ → ZMod 2 := fun d ↦ ε d - ε L
      have eta' : EtaPatternAt L (fun m : ℕ ↦ ε' (m.gcd L)) :=
        (etaTwist_pattern_iff lp _).mpr ⟨ε', by simp [ε'], fun n ↦ rfl⟩
      have tc := te.sub_eta eta'
      have const (n : ℕ) (hn : 0 < n) : (e - fun m : ℕ ↦ ε' (m.gcd L)) n = ε L := by
        simp only [Pi.sub_apply, ε', value n hn]
        ring
      have εL : ε L = 0 := by
        by_contra h
        have h1 : ε L = 1 := by
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ε L) with h0 | h0
          · exact absurd h0 h
          · exact h0
        exact nc L ⟨j, hj, pow2⟩ _ tc (fun n hn ↦ (const n hn).trans h1)
      have eqn : e = fun m : ℕ ↦ ε' (m.gcd L) := by
        funext n
        rcases n.eq_zero_or_pos with rfl | hn
        · simp [ε', zero0]
        · simp only [ε', value n hn, εL, sub_zero]
      rw [eqn]
      exact eta'

end OggCES.J0.DyadicCharacter
