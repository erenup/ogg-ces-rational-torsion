import OggCES.OddSquareEtaUnit
import OggCES.DyadicPrimeSquareDepletion
import OggCES.DyadicInertPrimeKernel
import OggCES.GenusZeroUnitFactorization

/-! # From prime level to all odd prime powers in the quadratic case -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor PadicDisc LargePrime UpstreamModular

/-- Once the zero-pattern kernel is known on each power of p, the prime
level is the only base case. The unit on level p² realizes every depleted
pattern, and the actual field norm handles the other factor. -/
theorem dyadic_prime_powers_of_kernel {p : ℕ} (prime : p.Prime) (odd : Odd p)
    (base : OggCES.UnitFactorization (openDivisor prime.ne_zero) 2)
    (kernel : ∀ a : ℕ, ∀ f : Functions (p^(a+1)),
      Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f →
      (∃ u : Functions (p^(a+1)), openDivisor (pow_ne_zero _ prime.ne_zero) u=0 ∧ rationalFourierPattern 2 _ u=rationalFourierPattern 2 _ f) →
      Splits (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f)
    (b : ℕ) : OggCES.UnitFactorization (openDivisor (N:=p^b) (pow_ne_zero _ prime.ne_zero)) 2 := by
  let : Fact p.Prime := ⟨prime⟩
  suffices lift : ∀ {N : ℕ} (np : 0<N), N=p^b → OggCES.UnitFactorization (openDivisor np.ne') 2 by
    exact lift (pow_pos prime.pos b) rfl
  induction b with
  | zero =>
    intro N np eqn
    obtain rfl : N=1 := by simpa using eqn
    exact unit_factorization_genus_zero (N:=1) (by decide) 2
  | succ a ih =>
    intro N np eqn
    cases a with
    | zero =>
      obtain rfl : N=p := by simpa using eqn
      exact base
    | succ k =>
      let M := p^(k+1)
      have mp : 0<M := pow_pos prime.pos _
      have bad : p∣M := dvd_pow_self p (Nat.succ_ne_zero k)
      have shape : p^(k+1+1)=p*M := pow_succ' p _
      have high := eqn.trans shape
      clear eqn
      subst N
      apply dyadic_square_depletion mp bad odd (ih mp rfl)
      intro f div dep
      have step {N : ℕ} (np : 0<N) (level : p^2∣N) (eqn : N=p^(k+1+1)) (g : Functions N)
          (dg : Allowed (openDivisor np.ne') 2 g) (ug : patternU p (rationalFourierPattern 2 N g)=0) :
          Splits (openDivisor np.ne') 2 g := by
        subst N
        apply kernel (k+1) g dg
        obtain ⟨t,_,dt,pat⟩ := odd_square_eta_cube_unit np odd level
        let e := rationalFourierPattern 2 _ g
        refine ⟨(e 1).val • t,by rw [map_nsmul,dt,nsmul_zero],?_⟩
        rw [map_nsmul]
        funext n
        change (e 1).val • rationalFourierPattern 2 _ t n = e n
        rw [pat,nsmul_eq_mul,ZMod.natCast_zmod_val]
        have value := dyadic_prime_power_depleted_pattern prime odd (k+1+1) g dg ug n
        change e n = if p^2∣n then 0 else e 1 at value
        rw [value]
        split <;> simp
      exact step (Nat.mul_pos prime.pos mp) (by simpa [pow_two] using Nat.mul_dvd_mul_left p bad) shape.symm f div dep

/-- For p ≡ 3 mod 4 the kernel hypothesis is discharged on every power;
only the assertion at level p enters the induction. -/
theorem dyadic_inert_prime_powers {p : ℕ} (prime : p.Prime) (inert : p%4=3)
    (base : OggCES.UnitFactorization (openDivisor prime.ne_zero) 2) (b : ℕ) :
    OggCES.UnitFactorization (openDivisor (N:=p^b) (pow_ne_zero _ prime.ne_zero)) 2 :=
  dyadic_prime_powers_of_kernel prime (prime.odd_of_ne_two (by omega)) base
    (fun a f div ↦ (inert_prime_power_splits_iff_realized prime inert a f div).mpr) b

end OggCES.J0.DyadicCharacter

