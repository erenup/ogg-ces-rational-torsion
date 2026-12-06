import OggCES.DyadicSplitPrimeKernel

/-! # The quadratic kernel lemma for every odd prime power -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter PadicDisc LargePrime

/-- The full-level case of the quadratic kernel lemma, including the rational scalar. -/
theorem rational_square_kernel_one (f : Functions 1) (x : tower) (power : x^2=fieldEmbedding 1 f.toMul.val) :
    ∃ (k : ℕ) (c : ℚˣ) (h : Functions 1), k≤1 ∧
      f=Additive.ofMul (Units.map (algebraMap ℚ (jField 1)).toMonoidHom c)+k • jMinus1728 1+2 • h := by
  have nx : x≠0 := fun z ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [z]; norm_num))
  obtain ⟨k,ψ,small,_,_,law⟩ := tower_multiplier_odd_level one_pos (by decide : Odd 1) nx _ power
  have tr : ψ=1 := by
    apply MonoidHom.ext
    intro t
    rw [show t=1 from Subsingleton.elim _ _,map_one,map_one]
  obtain ⟨c,h,fac⟩ := rational_factor_of_sign one_pos f power k
    (fun g ↦ by simpa only [tr,MonoidHom.one_apply,Units.val_one,mul_one] using law g)
  exact ⟨k,c,h,small,fac⟩

/-- The manuscript's K2 at every positive power of an odd prime. The same
unit serves for every rational function at that level. At a split prime it
is the pullback of (η(z)/η(pz))⁶, and at an inert prime it is the identity.
The exceptional exponent of j−1728 and the unit exponent both lie in {0,1}. -/
theorem odd_prime_power_quadratic_kernel {p : ℕ} (prime : p.Prime) (odd : Odd p) (a : ℕ) :
    let N := p^(a+1)
    let d := dvd_pow_self p (Nat.succ_ne_zero a)
    ∃ U : Functions N, openDivisor (pow_ne_zero _ prime.ne_zero) U=0 ∧ rationalFourierPattern 2 N U=0 ∧
      (p%4=3 → U=0) ∧
      (p%4=1 → ∃ u : Functions p, RationalUnit.RepresentsUnit u (fun z ↦ etaRatio p z^6) ∧
        U=Forgetful.pullFunctions d u) ∧
      ∀ (f : Functions N) (x : tower), x^2=fieldEmbedding N f.toMul.val →
        ∃ (δ k : ℕ) (c : ℚˣ) (h : Functions N), δ≤1 ∧ k≤1 ∧
        f=Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+δ • U+k • jMinus1728 N+2 • h := by
  dsimp only
  let : Fact p.Prime := ⟨prime⟩
  have p2 : p≠2 := by obtain ⟨m,hm⟩ := odd; omega
  let := ZMod.isCyclic_units_of_prime_pow p prime p2 (a+1)
  let np := pow_pos prime.pos (a+1)
  let d := dvd_pow_self p (Nat.succ_ne_zero a)
  by_cases inert : p%4=3
  · refine ⟨0,map_zero _,map_zero _,fun _ ↦ rfl,fun h ↦ by omega,?_⟩
    intro f x power
    have nx : x≠0 := fun z ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [z]; norm_num))
    obtain ⟨k,ψ,small,even,sq,law⟩ := tower_multiplier_odd_level np odd.pow nx _ power
    have tr := trivial_even_quadratic_of_cyclic (no_root_neg_one_of_inert d inert) ψ even sq
    obtain ⟨c,h,fac⟩ := rational_factor_of_sign np f power k
      (fun g ↦ by simpa only [tr,MonoidHom.one_apply,Units.val_one,mul_one] using law g)
    exact ⟨0,k,c,h,by decide,small,by simpa only [zero_nsmul,add_zero] using fac⟩
  · have split : p%4=1 := by obtain ⟨m,hm⟩ := odd; omega
    obtain ⟨u,rep,unit,zero,fac⟩ := factorization_at_split_divisor prime split d np odd.pow
    exact ⟨Forgetful.pullFunctions d u,unit,zero,fun h ↦ (inert h).elim,fun _ ↦ ⟨u,rep,rfl⟩,fac⟩

/-- For an even open divisor at an arbitrary positive odd prime-power
level, the tower contains a square root exactly when the normalized binary
Euler exponents vanish. -/
theorem odd_prime_power_square_iff {p : ℕ} (prime : p.Prime) (odd : Odd p) (a : ℕ)
    (f : Functions (p^(a+1))) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f) :
    (∃ x : tower, x^2=fieldEmbedding _ f.toMul.val) ↔ rationalFourierPattern 2 _ f=0 := by
  refine ⟨?_,tower_square_of_zero_pattern (pow_pos prime.pos _) f div⟩
  rintro ⟨x,power⟩
  obtain ⟨U,_,zero,_,_,factor⟩ := odd_prime_power_quadratic_kernel prime odd a
  obtain ⟨δ,k,c,h,_,_,fac⟩ := factor f x power
  rw [fac,map_add,map_add,map_add,map_nsmul,map_nsmul,map_nsmul,rational_constant_pattern,
    zero,(j_minus_1728_unitPart_square _).2,nsmul_zero,nsmul_zero,zero_add,zero_add,zero_add]
  ext n
  simp [nsmul_eq_mul,show (2:ZMod 2)=0 by decide]

end OggCES.J0.DyadicCharacter

