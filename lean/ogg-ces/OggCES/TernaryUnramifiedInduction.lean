import OggCES.TernaryUnramifiedNormStep
import OggCES.CubicSupportedAllLevels
import OggCES.BadPrimeComparison
import OggCES.RationalLevelInduction

/-! # The cubic level induction when every prime factor is 1 modulo three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor LargePrime PadicDisc
local notation "pat" => rationalFourierPattern 3

private theorem good_of_dvd {M N : ℕ} (good : GoodFactors N) (d : M ∣ N) : GoodFactors M :=
  fun p hp hpM ↦ good p hp (hpM.trans d)

private theorem good_mul_prime {L r : ℕ} (good : GoodFactors L) (dr : r ∣ L) : GoodFactors (L*r) := by
  intro q hq dq
  rcases hq.dvd_mul.mp dq with h | h
  · exact good q hq h
  · exact good q hq (h.trans dr)

private theorem shape_of_factor {L : ℕ} (pos : 0 < L) (f : Functions L) (fac : Splits (openDivisor pos.ne') 3 f)
    (n : ℕ) (hn : 0 < n) : pat L f n = pat L f (n.gcd L) := by
  obtain ⟨u,h,hu,rfl⟩ := fac
  simpa [map_nsmul,nsmul_eq_mul,show (3:ZMod 3)=0 from by decide] using (RationalUnit.analyticUnits 3 pos).shape pos u hu n hn

/-- Remove a prime congruent to one modulo three at any positive level. -/
theorem descend_matching_prime_all {L a r : ℕ} (pos : 0<L) (hr : r.Prime) (dr : r ∣ L) (rt : (r:ZMod 3)=1)
    (hra : ¬r ∣ a) (f : Functions L) (allowed : Allowed (openDivisor pos.ne') 3 f)
    (aux : Auxiliary a (pat L f)) (off : ∀ n>0, ¬r ∣ n → pat L f n = pat L f (n.gcd L))
    (lower : ∀ v : Functions (L/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos).ne') 3 v →
      Auxiliary a (pat (L/r) v) → Splits (openDivisor (Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos).ne') 3 v) :
    Splits (openDivisor pos.ne') 3 f := by
  have away (n : ℕ) (hn : 0<n) (dn : ¬r ∣ n) : pat L f n = pat L f (n.gcd (ordCompl[r] L)) := by
    have cop := (hr.coprime_iff_not_dvd.mpr dn).pow_left (L.factorization r)
    have eqn := cop.gcd_mul_right_cancel_right (ordCompl[r] L)
    have decomp : ordCompl[r] L * ordProj[r] L = L := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self L r)
    rw [decomp] at eqn
    exact (off n hn dn).trans (congrArg (pat L f) eqn)
  obtain ⟨u,hu,hdiff,hup⟩ := remove_away pos hr dr rt f allowed (pat L f) away
  obtain ⟨v,hv,ev,diff⟩ := descend_cubic_supported pos hr dr (coprime_norm_degree rt) (f-u) hdiff (fun n hn h ↦ by rw [hup n hn,if_neg h])
  have eval (n : ℕ) (hn : 0<n) : pat (L/r) v n = pat L f (n*r) := by
    rw [ev n,hup _ (Nat.mul_pos hn hr.pos),if_pos (dvd_mul_left _ _)]
  have haux : Auxiliary a (pat (L/r) v) := by
    intro q hq hqa
    obtain ⟨ne,sq,dep⟩ := aux q hq hqa
    have hne : q ≠ r := fun e ↦ hra (e ▸ hqa)
    refine ⟨ne,sq,fun n hn ↦ ?_⟩
    simpa only [patternU,eval _ hn,eval _ (Nat.mul_pos hn hq.pos),
      mul_dvd_iff_left hq hr hne,Nat.mul_right_comm n r q] using dep (n*r) (Nat.mul_pos hn hr.pos)
  obtain ⟨w,h,zw,rfl⟩ := lower v hv haux
  have pulled : Splits (openDivisor pos.ne') 3 (pull L r (w+3 • h)) :=
    ⟨pull L r w,pull L r h,by rw [Degeneracy.pull_principal_quotient pos.ne' hr.ne_zero dr,zw,map_zero],by simp⟩
  simpa using splits_add (splits_add diff pulled) (splits_unit hu)

set_option linter.unusedVariables false in
/-- Shallow-level specialization with the original explicit index hypotheses. -/
theorem descend_matching_prime {L a r : ℕ} (pos : 0<L) (hr : r.Prime) (dr : r ∣ L) (rt : (r:ZMod 3)=1)
    (depth : ¬9 ∣ L) (index : ¬3 ∣ (CongruenceSubgroup.Gamma0 L).index) (hra : ¬r ∣ a) (f : Functions L) (allowed : Allowed (openDivisor pos.ne') 3 f)
    (aux : Auxiliary a (pat L f)) (off : ∀ n>0, ¬r ∣ n → pat L f n = pat L f (n.gcd L))
    (lower : ∀ v : Functions (L/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos).ne') 3 v →
      Auxiliary a (pat (L/r) v) → Splits (openDivisor (Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos).ne') 3 v) :
    Splits (openDivisor pos.ne') 3 f := by
  exact descend_matching_prime_all pos hr dr rt hra f allowed aux off lower

/-- Strong induction on the part M of D whose primes still have to be
depleted. The fixed factor b is arbitrary, including levels divisible by nine. -/
theorem splits_by_depletion_all {b : ℕ} (bp : 0<b)
    (base : ∀ D (dp : 0<D), GoodFactors D → ∀ f : Functions (b*D),
      Allowed (openDivisor (Nat.mul_pos bp dp).ne') 3 f →
      (∀ r, r.Prime → r ∣ D → r^2 ∣ D ∧ Depleted r (pat (b*D) f)) →
      Splits (openDivisor (Nat.mul_pos bp dp).ne') 3 f)
    (M : ℕ) : ∀ a D L, D = M*a → L = b*D → ∀ pos : 0<L, GoodFactors D →
    ∀ f : Functions L, Allowed (openDivisor pos.ne') 3 f → Auxiliary a (pat L f) →
      Splits (openDivisor pos.ne') 3 f := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a D L hD lev pos good f hf aux
    let _ : NeZero L := ⟨pos.ne'⟩
    have dp : 0<D := Nat.pos_of_mul_pos_left (lev ▸ pos)
    have hM : 0<M := Nat.pos_of_mul_pos_right (hD ▸ dp)
    have haD : a ∣ D := hD ▸ dvd_mul_left a M
    by_cases fresh : ∃ r, r.Prime ∧ r ∣ D ∧ ¬r ∣ a
    · obtain ⟨r,hr,dr,hra⟩ := fresh
      let _ : Fact r.Prime := ⟨hr⟩
      have dM : r ∣ M := (hr.dvd_mul.mp (hD ▸ dr)).resolve_right hra
      have drL : r ∣ L := lev ▸ dr.trans (dvd_mul_left D b)
      have ne : r ≠ 3 := by
        rintro rfl
        exact (hr.coprime_iff_not_dvd.mp (good_coprime_three good)) dr
      have reduced := ih (M/r) (Nat.div_lt_self hM hr.one_lt)
      obtain ⟨flat,hflat,hpat⟩ := ((BadHecke.comparison 3 pos drL).toTranslationNorm hr).deplete f hf
      have haux : Auxiliary (r^2*a) (pat (L*r) flat) := by
        intro q hq hd
        rcases hq.dvd_mul.mp hd with qr | qa
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow qr)
          refine ⟨ne,dvd_mul_right _ _,depleted_congr hq ?_ hpat⟩
          exact fun n _ ↦ congrFun (patternU_depletion _ hq.pos (cast_ne_zero_of_prime hq ne)) n
        · obtain ⟨qne,sq,dep⟩ := aux q hq qa
          have qr : q ≠ r := fun e ↦ hra (e ▸ qa)
          exact ⟨qne,dvd_mul_of_dvd_right sq _,depleted_congr hq (depleted_depletion hq hr qr ne _ dep) hpat⟩
      have eqFlat : D*r = M/r*(r^2*a) := by
        calc D*r = (M/r*r)*a*r := by rw [Nat.div_mul_cancel dM,hD]
             _ = _ := by ring
      have fac := reduced _ (D*r) (L*r) eqFlat (by rw [lev,Nat.mul_assoc])
        (Nat.mul_pos pos hr.pos) (good_mul_prime good dr) flat hflat haux
      have lowerEq : D/r = M/r*a := by
        calc D/r = (M/r*a*r)/r := by rw [Nat.mul_right_comm (M/r) a r,Nat.div_mul_cancel dM,hD]
             _ = _ := Nat.mul_div_cancel _ hr.pos
      have lowerLevel : L/r = b*(D/r) := by
        calc L/r = (b*(D/r)*r)/r := by rw [Nat.mul_assoc,Nat.div_mul_cancel dr,lev]
             _ = _ := Nat.mul_div_cancel _ hr.pos
      refine descend_matching_prime_all pos hr drL (good r hr dr)
        hra f hf aux ?_ (reduced a (D/r) (L/r) lowerEq lowerLevel
        (Nat.div_pos (Nat.le_of_dvd pos drL) hr.pos) (good_of_dvd good (Nat.div_dvd_of_dvd dr)))
      intro n hn dn
      have cop := hr.coprime_iff_not_dvd.mpr dn
      have below : ¬r ∣ n.gcd L := fun h ↦ dn (h.trans (Nat.gcd_dvd_left n L))
      have divpos := Nat.gcd_pos_of_pos_left L hn
      simpa only [cop.gcd_mul_right_cancel_right L,hpat _ hn,hpat _ divpos,depletion_of_not_dvd _ dn,
        depletion_of_not_dvd _ below] using shape_of_factor (Nat.mul_pos pos hr.pos) flat fac n hn
    · subst L
      apply base D dp good f hf
      intro r hr dr
      have da : r ∣ a := by_contra fun h ↦ fresh ⟨r,hr,dr,h⟩
      obtain ⟨_,sq,dep⟩ := aux r hr da
      exact ⟨sq.trans haD,dep⟩

set_option linter.unusedVariables false in
/-- Specialization of the depletion induction with its original shallow-level hypotheses. -/
theorem splits_by_depletion {b : ℕ} (bp : 0<b)
    (valid : ∀ D, 0<D → GoodFactors D → ¬9 ∣ b*D ∧ ¬3 ∣ (CongruenceSubgroup.Gamma0 (b*D)).index)
    (base : ∀ D (dp : 0<D), GoodFactors D → ∀ f : Functions (b*D),
      Allowed (openDivisor (Nat.mul_pos bp dp).ne') 3 f →
      (∀ r, r.Prime → r ∣ D → r^2 ∣ D ∧ Depleted r (pat (b*D) f)) →
      Splits (openDivisor (Nat.mul_pos bp dp).ne') 3 f)
    (M : ℕ) : ∀ a D L, D = M*a → L = b*D → ∀ pos : 0<L, GoodFactors D →
    ∀ f : Functions L, Allowed (openDivisor pos.ne') 3 f → Auxiliary a (pat L f) →
      Splits (openDivisor pos.ne') 3 f := by
  exact splits_by_depletion_all bp base M

theorem splits_good_auxiliary (M : ℕ) : ∀ a L, L = M*a → ∀ pos : 0<L, GoodFactors L →
    ∀ f : Functions L, Allowed (openDivisor pos.ne') 3 f → Auxiliary a (pat L f) →
      Splits (openDivisor pos.ne') 3 f := by
  intro a L eqn
  refine splits_by_depletion (b:=1) (by decide) ?_ ?_ M a L L eqn (Nat.one_mul L).symm
  · intro D dp good
    have nt := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp (good_coprime_three good)
    simpa only [Nat.one_mul] using And.intro (fun h : 9 ∣ D ↦ nt ((by decide : 3 ∣ 9).trans h)) (good_index dp good)
  · intro D dp good
    have raw {L : ℕ} (eqn : L = D) (lp : 0<L) (f : Functions L)
        (allowed : Allowed (openDivisor lp.ne') 3 f)
        (dep : ∀ r, r.Prime → r ∣ D → r^2 ∣ D ∧ Depleted r (pat L f)) :
        Splits (openDivisor lp.ne') 3 f := by
      subst L
      exact splits_depleted_base dp good f allowed dep
    exact raw (Nat.one_mul D) (Nat.mul_pos (by decide : 0<1) dp)

/-- Theorem C(ii) at every positive level all of whose prime divisors
are congruent to one modulo three, for every rational modular function. -/
theorem cubic_factorization_good {N : ℕ} (pos : 0<N) (good : GoodFactors N) :
    OggCES.UnitFactorization (openDivisor pos.ne') 3 := by
  intro f D hd
  exact splits_good_auxiliary N 1 N (Nat.mul_one N).symm pos good f ⟨D,hd⟩
    (fun r hr h ↦ (hr.not_dvd_one h).elim)

end OggCES.J0.TernaryUnits
