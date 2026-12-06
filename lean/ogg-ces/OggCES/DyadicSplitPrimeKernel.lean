import OggCES.QuadraticPrimeWitness
import OggCES.DyadicTameSquareRoots
import OggCES.DyadicOddPrimePowerInduction

/-! # Quadratic kernel and norm descent at powers of split odd primes -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter
  PadicDisc LargePrime UpstreamModular

/-- At an odd cyclic level over a split prime one rational modular unit
suffices for all tower squares. The residual elliptic exponent is zero or
one, and the scalar and square factor lie in the rational field. -/
theorem factorization_at_split_divisor {p N : ℕ} (prime : p.Prime) (res : p%4=1)
    (d : p∣N) [IsCyclic (ZMod N)ˣ] (np : 0<N) (odd : Odd N) :
    ∃ u : Functions p, RationalUnit.RepresentsUnit u (fun z ↦ etaRatio p z^6) ∧
      let U := Forgetful.pullFunctions d u
      openDivisor np.ne' U=0 ∧ rationalFourierPattern 2 N U=0 ∧
      ∀ (f : Functions N) (x : tower), x^2=fieldEmbedding N f.toMul.val →
        ∃ (δ k : ℕ) (c : ℚˣ) (h : Functions N), δ≤1 ∧ k≤1 ∧
        f=Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+δ • U+k • jMinus1728 N+2 • h := by
  obtain ⟨u,y,e,χ,rep,du,zero,py,nt,sq,law⟩ := split_prime_quadratic_witness prime res
  exact ⟨u,rep,factorization_above_tame_unit prime.pos np d odd u e χ du zero py nt sq law⟩

/-- An even open divisor eliminates the possible elliptic factor at every
odd cyclic level divisible by a split prime. -/
theorem split_of_tower_square_at_split_divisor {p N : ℕ} (prime : p.Prime) (res : p%4=1)
    (d : p∣N) [IsCyclic (ZMod N)ˣ] (np : 0<N) (odd : Odd N)
    (f : Functions N) (div : Allowed (openDivisor np.ne') 2 f)
    {x : tower} (power : x^2=fieldEmbedding N f.toMul.val) :
    Splits (openDivisor np.ne') 2 f := by
  obtain ⟨_,_,du,_,factor⟩ := factorization_at_split_divisor prime res d np odd
  obtain ⟨_,_,_,_,_,_,fac⟩ := factor f x power
  exact split_of_tame_factorization np div du fac

/-- At every positive power of a split prime, a realizable binary pattern
gives a genuine rational unit-times-square factorization. -/
theorem split_prime_power_of_realized {p : ℕ} (prime : p.Prime) (res : p%4=1) (a : ℕ)
    (f : Functions (p^(a+1))) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f)
    (realized : ∃ u : Functions (p^(a+1)), openDivisor (pow_ne_zero _ prime.ne_zero) u=0 ∧
      rationalFourierPattern 2 _ u=rationalFourierPattern 2 _ f) :
    Splits (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f := by
  let : Fact p.Prime := ⟨prime⟩
  have p2 : p≠2 := by omega
  let := ZMod.isCyclic_units_of_prime_pow p prime p2 (a+1)
  obtain ⟨u,du,pu⟩ := realized
  obtain ⟨D,eqD⟩ := div
  have inside : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 (f-u) :=
    ⟨D,by rw [map_sub,du,sub_zero,eqD]⟩
  have zero : rationalFourierPattern 2 _ (f-u) = 0 := by rw [map_sub,pu,sub_self]
  obtain ⟨x,hx⟩ := tower_square_of_zero_pattern (pow_pos prime.pos _) (f-u) inside zero
  obtain ⟨v,h,dv,fac⟩ := split_of_tower_square_at_split_divisor prime res
    (dvd_pow_self p (Nat.succ_ne_zero a)) (pow_pos prime.pos _) (prime.odd_of_ne_two p2).pow (f-u) inside hx
  exact ⟨u+v,h,by rw [map_add,du,dv,add_zero],by rw [← sub_add_cancel f u,fac]; abel⟩

/-- At every odd prime the dyadic factorization for all powers reduces to
the prime level. This includes the elliptic levels p ≡ 1 modulo four. -/
theorem dyadic_all_odd_prime_powers {p : ℕ} (prime : p.Prime) (odd : Odd p)
    (base : OggCES.UnitFactorization (openDivisor prime.ne_zero) 2) (b : ℕ) :
    OggCES.UnitFactorization (openDivisor (pow_ne_zero b prime.ne_zero)) 2 := by
  by_cases inert : p%4=3
  · exact dyadic_inert_prime_powers prime inert base b
  have res : p%4=1 := by obtain ⟨k,hk⟩ := odd; omega
  exact dyadic_prime_powers_of_kernel prime odd base (split_prime_power_of_realized prime res) b

end OggCES.J0.DyadicCharacter

