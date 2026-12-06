import OggCES.DyadicOddCharacter
import OggCES.DyadicSignDescent
import OggCES.DyadicCoarseJShift
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # The quadratic kernel lemma at inert odd prime-power levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CubicCharacter IntegralFourier FourierDivisor PadicDisc LargePrime

/-- For a cyclic unit group in which −1 is not a square, the only even
quadratic Dirichlet character is the trivial one. -/
theorem trivial_even_quadratic_of_cyclic {N : ℕ} [IsCyclic (ZMod N)ˣ] {C : Type*} [Group C]
    (noRoot : ¬ ∃ a : ZMod N, a^2 = -1) (ψ : (ZMod N)ˣ →* C) (central : ψ (-1)=1)
    (sq : ∀ u, (ψ u)^2=1) : ψ = 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod N)ˣ)
  obtain ⟨n,hn⟩ := hg (-1)
  change g^n = -1 at hn
  have odd : Odd n := by
    apply Int.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have square : (g^k)^2 = (-1:(ZMod N)ˣ) := by rw [pow_two,← zpow_add,← hk,hn]
    have val := congrArg Units.val square
    exact noRoot ⟨((g^k:(ZMod N)ˣ):ZMod N),val⟩
  obtain ⟨k,eqk⟩ := odd
  have eg : (ψ g)^n=1 := by rw [← map_zpow,hn,central]
  rw [eqk,zpow_add,zpow_one,zpow_mul] at eg
  have sg : (ψ g)^(2:ℤ)=1 := by exact_mod_cast sq g
  rw [sg,one_zpow,one_mul] at eg
  ext u
  obtain ⟨j,rfl⟩ := hg u
  simp [eg]

/-- At every positive odd level with cyclic unit group and no square root
of −1, a rational function which is a square in the full tower is a rational
modular unit times a rational square on X₀(N). -/
theorem split_and_pattern_of_tower_square_inert {N : ℕ} [IsCyclic (ZMod N)ˣ] (np : 0<N) (odd : Odd N)
    (noRoot : ¬ ∃ a : ZMod N, a^2= -1) (f : Functions N) (root : ∃ x : tower, x^2=fieldEmbedding N f.toMul.val) :
    Splits (openDivisor np.ne') 2 f ∧ rationalFourierPattern 2 N f = 0 := by
  obtain ⟨x,power⟩ := root
  have nx : x ≠ 0 := fun e ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [e]; norm_num))
  obtain ⟨k,ψ,_,even,sq,law⟩ := tower_multiplier_odd_level np odd nx _ power
  have tr := trivial_even_quadratic_of_cyclic noRoot ψ even sq
  obtain ⟨u,h,du,pu,fac⟩ := factor_of_sign_multiplier np f power k
    (fun g ↦ by simpa only [tr,MonoidHom.one_apply,Units.val_one,mul_one] using law g)
  obtain ⟨v,b,dv,ej⟩ := jMinus1728_split_of_no_root np noRoot
  constructor
  · refine ⟨u+k • v,k • b+h,by rw [map_add,du,map_nsmul,dv,nsmul_zero,zero_add],?_⟩
    rw [fac,ej,nsmul_add,two_nsmul,two_nsmul,nsmul_add]
    abel
  · rw [fac,map_add,map_add,map_nsmul,map_nsmul,pu,(j_minus_1728_unitPart_square N).2]
    ext n
    simp [nsmul_eq_mul,show (2:ZMod 2)=0 by decide]

/-- K2 at all positive powers of primes p≡3 mod 4. No divisor hypothesis
is required of the rational function whose square root lies in the tower. -/
theorem inert_prime_power_kernel {p : ℕ} (prime : p.Prime) (inert : p%4=3) (a : ℕ)
    (f : Functions (p^(a+1))) (root : ∃ x : tower, x^2=fieldEmbedding _ f.toMul.val) :
    Splits (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f ∧ rationalFourierPattern 2 _ f = 0 := by
  have p2 : p ≠ 2 := by omega
  let : Fact p.Prime := ⟨prime⟩
  let := ZMod.isCyclic_units_of_prime_pow p prime p2 (a+1)
  exact split_and_pattern_of_tower_square_inert (pow_pos prime.pos _) (prime.odd_of_ne_two p2).pow
    (no_root_neg_one_of_inert (dvd_pow_self p (Nat.succ_ne_zero a)) inert) f root

/-- In particular, zero normalized Euler exponents suffice for rational
unit-times-square descent at these prime powers, using the integer CDT. -/
theorem inert_prime_power_zero_pattern {p : ℕ} (prime : p.Prime) (inert : p%4=3) (a : ℕ)
    (f : Functions (p^(a+1))) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f)
    (zero : rationalFourierPattern 2 _ f = 0) : Splits (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f :=
  (inert_prime_power_kernel prime inert a f (tower_square_of_zero_pattern (pow_pos prime.pos _) f div zero)).1

/-- For an even open divisor at an inert prime power, tower squareness is
exactly equivalent to vanishing of every normalized Euler exponent mod two. -/
theorem inert_prime_power_square_iff {p : ℕ} (prime : p.Prime) (inert : p%4=3) (a : ℕ)
    (f : Functions (p^(a+1))) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f) :
    (∃ x : tower, x^2=fieldEmbedding _ f.toMul.val) ↔ rationalFourierPattern 2 _ f = 0 :=
  ⟨fun h ↦ (inert_prime_power_kernel prime inert a f h).2,
    tower_square_of_zero_pattern (pow_pos prime.pos _) f div⟩

/-- At an inert prime power the remaining question for an even open divisor
is realization of its Euler pattern by a rational modular unit. -/
theorem inert_prime_power_splits_iff_realized {p : ℕ} (prime : p.Prime) (inert : p%4=3) (a : ℕ)
    (f : Functions (p^(a+1))) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f) :
    let D := openDivisor (pow_ne_zero (a+1) prime.ne_zero)
    let P := rationalFourierPattern 2 (p^(a+1))
    Splits D 2 f ↔ ∃ u, D u=0 ∧ P u=P f := by
  dsimp only
  constructor
  · rintro ⟨u,h,du,rfl⟩
    refine ⟨u,du,?_⟩
    ext n
    simp [map_nsmul,nsmul_eq_mul,show (2:ZMod 2)=0 by decide]
  rintro ⟨u,du,pu⟩
  obtain ⟨A,eqA⟩ := div
  have div' : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 (f-u) := by
    exact ⟨A,by rw [map_sub,du,sub_zero,eqA]⟩
  have zero : rationalFourierPattern 2 _ (f-u) = 0 := by rw [map_sub,pu,sub_self]
  obtain ⟨v,h,dv,eqn⟩ := inert_prime_power_zero_pattern prime inert a (f-u) div' zero
  exact ⟨u+v,h,by rw [map_add,du,dv,add_zero],by rw [← sub_add_cancel f u,eqn]; abel⟩

end OggCES.J0.DyadicCharacter

