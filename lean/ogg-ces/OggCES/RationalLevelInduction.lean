import OggCES.RationalOpenUnitShape
import OggCES.CDTOddRationalDescent
import OggCES.BadPrimeComparison
import OggCES.GoodHeckeFourier
import OggCES.CompactCuspidalPrimary
import OggCES.CompactLevelOneGeometry
import OggCES.CompactPrincipalConstants
import OggCES.LargePrimeInduction

/-! The level induction on the rational field, its actual finite-place
divisor, the normalized compact curve, and the actual Hecke correspondence.
The induction uses ordinary and translated Fourier root criteria together
with the good-prime Hecke relation on compact principal divisors. -/

section
noncomputable section
namespace OggCES.J0.RationalLevel
open Function CongruenceFourier FourierDivisor IntegralFourier LargePrime PadicDisc
  OggCES.CDT.WeakFields
open scoped MatrixGroups
set_option maxHeartbeats 1600000

def principal {L : ℕ} (hl : 0<L) :=
  (CompactWeil.fourierPrincipal ℚ L hl.ne').comp
    (Units.map (functionHom hl.ne').toMonoidHom).toAdditive

/-- After multiplication by an integer prime to ℓ, the divisor of the
Hecke difference of an allowed function is ℓ times a compact principal
divisor. Both sides are taken in the genuine Weil divisor group. -/
def GoodHeckeDivisibility (ℓ : ℕ) : Prop :=
  ∀ {L r : ℕ} (hl : 0<L) (hr : r.Prime), ¬r∣L → ∀ f : Functions L,
    Allowed (openDivisor hl.ne') ℓ f → ∃ (m : ℕ) (g : Functions L), ℓ.Coprime m ∧
      m • principal hl (HeckeAtPrime.theta r (AffineHecke.onFunctions L r hl.ne' hr.ne_zero) f) =
        ℓ • principal hl g

theorem pattern_of_compact_principal_zero {ℓ L : ℕ} [Fact ℓ.Prime] (hl : 0<L) (f : Functions L)
    (e : principal hl f=0) : rationalFourierPattern ℓ L f=0 := by
  let u := Units.map (functionHom hl.ne').toMonoidHom f.toMul
  obtain ⟨d,hd⟩ := (CompactWeil.fourierPrincipal_kernel ℚ L hl.ne' u).mp e
  have nd : d≠0 := by rintro rfl; exact u.ne_zero (hd.trans (map_zero _))
  let v := Units.map (algebraMap ℚ (jField L)).toMonoidHom (Units.mk0 d nd)
  have eqv : f=Additive.ofMul v := by
    apply Units.ext (α:=jField L)
    apply (functionHom hl.ne').injective
    change (functionHom hl.ne') f.toMul.val=(functionHom hl.ne') (d : jField L)
    rw [map_ratCast]
    exact hd.trans (by simp)
  rw [eqv]
  exact rational_constant_pattern ℓ L _

theorem outside {ℓ L : ℕ} [Fact ℓ.Prime] (good : GoodHeckeDivisibility ℓ) (hL : 0<L)
    (f : Functions L) (allowed : Allowed (openDivisor hL.ne') ℓ f)
    (r : ℕ) (hr : r.Prime) (cop : ¬r∣L) :
    ∀ n>0, rationalFourierPattern ℓ L f (n*r)=rationalFourierPattern ℓ L f n := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let T := AffineHecke.onFunctions L r hL.ne' hr.ne_zero
  obtain ⟨m,g,cm,eqn⟩ := good hL hr cop f allowed
  have nz : (m:ZMod ℓ)≠0 := fun z ↦ (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp cm
    ((ZMod.natCast_eq_zero_iff m ℓ).mp z)
  have van : principal hL (m • HeckeAtPrime.theta r T f - ℓ • g)=0 := by
    rw [map_sub,map_nsmul,map_nsmul,eqn,sub_self]
  have pat := pattern_of_compact_principal_zero (ℓ:=ℓ) hL _ van
  have acts := GoodFourier.pattern_hecke (p:=ℓ) hL (hr.coprime_iff_not_dvd.mpr cop) f
  apply hecke_recurrence r hr.one_lt _ _
  intro n _
  have ev := congrFun pat n
  simp only [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply] at ev
  simp only [nsmul_eq_mul,ZMod.natCast_self,zero_mul,sub_zero] at ev
  have z := (mul_eq_zero.mp ev).resolve_left nz
  rw [HeckeAtPrime.theta_apply,map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,
    sub_eq_zero,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at z
  exact ((congrFun acts n).symm.trans z).trans (add_comm ..)

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "pat" => rationalFourierPattern ℓ

private theorem shape_of_splits {L : ℕ} (hL : 0<L) (f : Functions L)
    (hf : Splits (openDivisor hL.ne') ℓ f) (n : ℕ) (hn : 0<n) :
    pat L f n=pat L f (n.gcd L) := by
  obtain ⟨u,k,hu,rfl⟩ := hf
  simpa [map_nsmul,nsmul_eq_mul] using (RationalUnit.analyticUnits ℓ hL).shape hL u hu n hn

private theorem split_of_matching (crit : RootFourierCriteria ℓ) (hℓ : 5≤ℓ) {L : ℕ} (hL : 0<L)
    (f u : Functions L) (hf : Allowed (openDivisor hL.ne') ℓ f) (hu : openDivisor hL.ne' u=0)
    (hpat : ∀ n>0, pat L f n=pat L u n) : Splits (openDivisor hL.ne') ℓ f := by
  obtain ⟨y,hy⟩ := hf
  have hg : Allowed (openDivisor hL.ne') ℓ (f-u) := ⟨y,by simp [hy,hu]⟩
  have z : pat L (f-u)=0 := by
    funext n
    cases n with
    | zero => rfl
    | succ n => rw [map_sub,Pi.sub_apply,hpat _ (Nat.succ_pos _),sub_self]; rfl
  simpa using splits_add (splits_of_zero_pattern_of_criteria crit hL hℓ _ hg z) (splits_unit hu)

private theorem descend_matching (crit : RootFourierCriteria ℓ) (hℓ : 5 ≤ ℓ) {L a r : ℕ}
    (hL : 0 < L) (hr : r.Prime) (hrL : r ∣ L) (hra : ¬r ∣ a)
    (f : Functions L) (hf : Allowed (openDivisor hL.ne') ℓ f) (aux : Auxiliary a (pat L f))
    (off : ∀ n > 0, ¬r ∣ n → pat L f n = pat L f (n.gcd L))
    (lower : ∀ g : Functions (L/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd hL hrL) hr.pos).ne') ℓ g →
      Auxiliary a (pat (L/r) g) → Splits (openDivisor (Nat.div_pos (Nat.le_of_dvd hL hrL) hr.pos).ne') ℓ g) :
    Splits (openDivisor hL.ne') ℓ f := by
  let ε (d : ℕ) : ZMod ℓ := if r ∣ d then 0 else pat L f d
  obtain ⟨u, hu, hup⟩ := RationalUnit.realize_eta_pattern hL hℓ ε (by simp [ε, hrL])
  have hu' (n : ℕ) (hn : 0 < n) :
      pat L u n = if r ∣ n then 0 else pat L f n := by
    rw [hup n hn]
    by_cases h : r ∣ n
    · simp [ε, Nat.dvd_gcd_iff, h, hrL]
    · simpa [ε, Nat.dvd_gcd_iff, h] using (off n hn h).symm
  obtain ⟨y, hy⟩ := hf
  have hdiff : Allowed (openDivisor hL.ne') ℓ (f-u) := ⟨y, by simp [hu, hy]⟩
  obtain ⟨g, hg, hgp, difference⟩ := descend_supported_rational_of_criteria crit hL hr hrL hℓ (f-u) hdiff
    (fun n hn h => by rw [map_sub, Pi.sub_apply, hu' n hn, if_neg h, sub_self])
  have eval (n : ℕ) (hn : 0 < n) : pat (L/r) g n = pat L f (n*r) := by
    rw [hgp n hn]
    rw [map_sub, Pi.sub_apply, hu' (n*r) (Nat.mul_pos hn hr.pos), if_pos (dvd_mul_left _ _), sub_zero]
  have aux' : Auxiliary a (pat (L/r) g) := by
    intro q hq hqa
    obtain ⟨hqℓ, hsq, dep⟩ := aux q hq hqa
    have hne : q ≠ r := fun heq => hra (heq ▸ hqa)
    refine ⟨hqℓ, hsq, fun n hn => ?_⟩
    simpa only [patternU, eval _ hn, eval _ (Nat.mul_pos hn hq.pos),
      mul_dvd_iff_left hq hr hne, Nat.mul_right_comm n r q] using
      dep (n*r) (Nat.mul_pos hn hr.pos)
  obtain ⟨v, k, hv, rfl⟩ := lower g hg aux'
  have pulled : Splits (openDivisor hL.ne') ℓ (IntegralFourier.pull L r (v + ℓ • k)) :=
    ⟨IntegralFourier.pull L r v, IntegralFourier.pull L r k, by rw [Degeneracy.pull_principal_quotient hL.ne' hr.ne_zero hrL,hv,map_zero], by simp⟩
  simpa using splits_add (splits_add difference pulled) (splits_unit hu)

/-- Inductive form of the large-prime theorem. L = M a, and every prime
of the auxiliary factor a is already depleted and occurs there to exponent
at least two. On introducing a new depleted prime r the pair becomes
(M/r, r²a), at ambient level Lr. On pulling back from level L/r the pair
becomes (M/r, a). Both calls strictly decrease M, even if r² divides M. -/
theorem splits_of_auxiliary_of_criteria (crit : RootFourierCriteria ℓ) (hecke : GoodHeckeDivisibility ℓ) (hℓ : 5 ≤ ℓ) (M : ℕ) :
    ∀ a L, L = M*a → ∀ hL : 0 < L, ∀ f : Functions L, Allowed (openDivisor hL.ne') ℓ f →
      Auxiliary a (pat L f) → Splits (openDivisor hL.ne') ℓ f := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a L hLa hL f hf aux
    let _ : NeZero L := ⟨hL.ne'⟩
    have hM : 0 < M := Nat.pos_of_mul_pos_right (hLa ▸ hL)
    have haL : a ∣ L := hLa ▸ dvd_mul_left a M
    have out := outside hecke hL f hf
    have lower (r : ℕ) (hr : r.Prime) (hrL : r ∣ L) (hra : ¬r ∣ a)
        (off : ∀ n > 0, ¬r ∣ n → pat L f n = pat L f (n.gcd L)) :
        Splits (openDivisor hL.ne') ℓ f := by
      have hrM : r ∣ M := (hr.dvd_mul.mp (hLa ▸ hrL)).resolve_right hra
      have hlevel : L/r = (M/r)*a := by
        calc L/r = ((M/r)*a*r)/r := by rw [Nat.mul_right_comm (M/r) a r, Nat.div_mul_cancel hrM, hLa]
             _ = _ := Nat.mul_div_cancel _ hr.pos
      exact descend_matching crit hℓ hL hr hrL hra f hf aux off
        (ih (M/r) (Nat.div_lt_self hM hr.one_lt) a (L/r) hlevel
          (Nat.div_pos (Nat.le_of_dvd hL hrL) hr.pos))
    by_cases newPrime : ∃ r, r.Prime ∧ r ∣ L ∧ ¬r ∣ a ∧ r ≠ ℓ
    · obtain ⟨r, hr, hrL, hra, hrℓ⟩ := newPrime
      have hrM : r ∣ M := (hr.dvd_mul.mp (hLa ▸ hrL)).resolve_right hra
      let _ : Fact r.Prime := ⟨hr⟩
      obtain ⟨flat, hflat, hpat⟩ := ((BadHecke.comparison ℓ hL hrL).toTranslationNorm hr).deplete f hf
      have haux : Auxiliary (r^2*a) (pat (L*r) flat) := by
        intro q hq hd
        rcases hq.dvd_mul.mp hd with hqr | hqa
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqr)
          refine ⟨hrℓ, dvd_mul_right _ _, depleted_congr hq ?_ hpat⟩
          intro n _
          exact congrFun (patternU_depletion _ hq.pos (cast_ne_zero_of_prime hq hrℓ)) n
        · obtain ⟨hqℓ, hsq, hdep⟩ := aux q hq hqa
          have hne : q ≠ r := fun heq => hra (heq ▸ hqa)
          exact ⟨hqℓ, dvd_mul_of_dvd_right hsq _, depleted_congr hq
            (depleted_depletion hq hr hne hrℓ _ hdep) hpat⟩
      have hlevel : L*r = (M/r)*(r^2*a) := by
        calc L*r = ((M/r)*r)*a*r := by rw [Nat.div_mul_cancel hrM, hLa]
             _ = _ := by ring
      have hLr := Nat.mul_pos hL hr.pos
      have split := ih (M/r) (Nat.div_lt_self hM hr.one_lt) _ _ hlevel hLr flat hflat haux
      apply lower r hr hrL hra
      intro n hn hn'
      have hcop : r.Coprime n := hr.coprime_iff_not_dvd.mpr hn'
      have hgc := hcop.gcd_mul_right_cancel_right L
      have hgn : ¬r ∣ n.gcd L := fun h => hn' (h.trans (Nat.gcd_dvd_left n L))
      have hng := Nat.gcd_pos_of_pos_left L hn
      simpa only [hgc, hpat _ hn, hpat _ hng, depletion_of_not_dvd _ hn',
        depletion_of_not_dvd _ hgn] using shape_of_splits hLr flat split n hn
    · have cover (r : ℕ) (hr : r.Prime) (hrL : r ∣ L) (hne : r ≠ ℓ) : r ∣ a :=
        by_contra fun h => newPrime ⟨r,hr,hrL,h,hne⟩
      have trunc (n : ℕ) (hn : 0 < n) (avoid : ℓ ∣ n → ¬ℓ ∣ L) :
          pat L f n = pat L f (n.gcd L) := by
        apply gcd_of_depleted_factors _ hn out
        intro r hr hrn hrL
        have hne : r ≠ ℓ := fun h => (avoid (h ▸ hrn)) (h ▸ hrL)
        obtain ⟨h1,h2,h3⟩ := aux r hr (cover r hr hrL hne)
        exact ⟨h1, h2.trans haL, h3⟩
      by_cases hℓL : ℓ ∣ L
      · have hra : ¬ℓ ∣ a := fun h => (aux ℓ Fact.out h).1 rfl
        exact lower ℓ Fact.out hℓL hra (fun n hn hd => trunc n hn (fun h => (hd h).elim))
      · by_cases h1 : L = 1
        · have base (n : ℕ) (hp : 0<n) (e : n=1) : OggCES.UnitFactorization (openDivisor hp.ne') ℓ := by
            subst n; exact CompactLevelOne.fourier_factorization ℓ
          have hb := base L hL h1
          obtain ⟨y, hy⟩ := hf
          exact hb f y hy
        · obtain ⟨r, hr, hrL⟩ := Nat.exists_prime_and_dvd h1
          have hne : r ≠ ℓ := fun h => hℓL (h ▸ hrL)
          obtain ⟨_, hsq, hdep⟩ := aux r hr (cover r hr hrL hne)
          have hz := square_zero hr hne hdep hL (hsq.trans haL)
          obtain ⟨u, hu, hup⟩ := RationalUnit.realize_eta_pattern hL hℓ (pat L f) hz
          exact split_of_matching crit hℓ hL f u hf hu fun n hn =>
            (trunc n hn (fun _ => hℓL)).trans (hup n hn).symm

theorem splits_of_auxiliary (ihara : RadicalIhara ℓ) (hecke : GoodHeckeDivisibility ℓ) (hℓ : 5 ≤ ℓ) (M : ℕ) :
    ∀ a L, L = M*a → ∀ hL : 0 < L, ∀ f : Functions L, Allowed (openDivisor hL.ne') ℓ f →
      Auxiliary a (pat L f) → Splits (openDivisor hL.ne') ℓ f :=
  splits_of_auxiliary_of_criteria (rootFourierCriteria_of_radicalIhara hℓ ihara) hecke hℓ M

/-- The ordinary (undepleted) statement at every positive level. -/
theorem all_levels_of_criteria (crit : RootFourierCriteria ℓ) (hecke : GoodHeckeDivisibility ℓ)
    (hℓ : 5 ≤ ℓ) (L : ℕ) (hL : 0 < L) : OggCES.UnitFactorization (openDivisor hL.ne') ℓ := by
  intro f y hy
  exact splits_of_auxiliary_of_criteria crit hecke hℓ L 1 L (Nat.mul_one L).symm hL f ⟨y, hy⟩
    (fun r hr h => (hr.not_dvd_one h).elim)

theorem all_levels (ihara : RadicalIhara ℓ) (hecke : GoodHeckeDivisibility ℓ) (hℓ : 5 ≤ ℓ) (L : ℕ) (hL : 0 < L) :
    OggCES.UnitFactorization (openDivisor hL.ne') ℓ :=
  all_levels_of_criteria (rootFourierCriteria_of_radicalIhara hℓ ihara) hecke hℓ L hL

/-- The higher powers in the same level induction, including for k=0. -/
theorem all_levels_prime_powers (ihara : RadicalIhara ℓ) (hecke : GoodHeckeDivisibility ℓ) (hℓ : 5 ≤ ℓ) (L : ℕ) (hL : 0 < L)
    (k : ℕ) : OggCES.UnitFactorization (openDivisor hL.ne') (ℓ ^ k) :=
  OggCES.factorization_pow _ (Fact.out : ℓ.Prime).ne_zero (all_levels ihara hecke hℓ L hL) k


/-- The three ℓ-primary subgroups on the proper normalized Fourier curve
agree, conditional only on radical Ihara and the good Hecke divisor relation. -/
theorem three_primary (ihara : RadicalIhara ℓ) (hecke : GoodHeckeDivisibility ℓ)
    (hℓ : 5≤ℓ) (N : ℕ) (hn : 0<N) :
    let J := CompactWeil.degreeZeroClasses ℚ N hn.ne'
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = CompactChart.geometricBoundaryClasses N hn.ne' ⊓ P ∧
      CompactChart.geometricBoundaryClasses N hn.ne' ⊓ P = CompactChart.boundaryClasses N hn.ne' ℚ ⊓ P :=
  CompactChart.three_primary_of_fourier_factorization N hn.ne' Fact.out (all_levels ihara hecke hℓ N hn)

end OggCES.J0.RationalLevel
