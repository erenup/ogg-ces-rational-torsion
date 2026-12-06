import OggCES.GammaOneCompositeTranslation
import OggCES.GammaOneTwelfthPowerDescent
import OggCES.GammaOneYangScaledTranslation
import OggCES.GammaOneYangProductOrders

/-! # The residue-sum condition at the exceptional primes of prime-level descent -/

noncomputable section

namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.PrincipalCharacter

variable {p : ℕ}
local notation "F" => x1FunctionField p
local notation "I" => rationalFunctionHom F

private theorem order_scaled_quotient (v : GeometricPlace p) (k : ℕ) (f u : Fˣ) :
    v.ord (I (f^k/u).val) = (k:ℤ)*v.ord (I f.val) - v.ord (I u.val) := by
  change geometricOrderHom v (.ofMul (f^k/u)) = _
  rw [ofMul_div, ofMul_pow, map_sub, map_nsmul, nsmul_eq_mul]
  rfl

private theorem order_of_rational_factor (v : GeometricPlace p) (n : ℕ) (f h : Fˣ) (c : ℚ)
    (hc : c ≠ 0) (eqn : f.val = (c:F)*h.val^n) : v.ord (I f.val) = (n:ℤ)*v.ord (I h.val) := by
  have co : v.ord (I (c:F)) = 0 := by
    rw [map_ratCast, ← map_ratCast (algebraMap (AlgebraicClosure ℚ) ↥(x1FunctionFieldBar p)) c]
    exact ConstantReduction.ord_algebraMap v (by exact_mod_cast hc)
  rw [eqn,map_mul,v.ord_mul ((map_ne_zero I).mpr (Rat.cast_ne_zero.mpr hc))
    ((map_ne_zero I).mpr (pow_ne_zero _ h.ne_zero)),co,zero_add,map_pow]
  simpa only [zpow_natCast] using v.ord_zpow (I h.val) (n:ℤ)

/-- If the Euler exponents off p are given by signed residue classes, their
sum vanishes modulo ℓ for ℓ=2 and ℓ=3. The proof evaluates a twelfth-power
Yang correction at an actual cusp in the cyclotomic orbit. -/
theorem prime_residue_sum_zero {ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (large : 5 ≤ p) (small : ℓ=2 ∨ ℓ=3)
    (f : Fˣ) (ord : HeckeRelation.OpenDivisible p ℓ f) (c : ℕ → ZMod ℓ)
    (residues : ∀ n>0, ¬p ∣ n → Fourier.pattern p ℓ (.ofMul f) n = c (representative p n)) :
    ∑ i ∈ indices p, c i = 0 := by
  let pp := (Fact.out : p.Prime)
  let lp := (Fact.out : ℓ.Prime)
  have different : p ≠ ℓ := by rcases small with rfl | rfl <;> omega
  have cop := (Nat.coprime_primes pp lp).mpr different
  have p0 : (p:ZMod ℓ) ≠ 0 := fun eqn ↦
    (lp.coprime_iff_not_dvd.mp cop.symm) ((ZMod.natCast_eq_zero_iff p ℓ).mp eqn)
  let a (i : ℕ) := (c i/(p:ZMod ℓ)).val
  let m (i : ℕ) : ℤ := (p:ℤ)*a i
  have lift (i : ℕ) : (m i : ZMod ℓ) = c i := by
    simp only [m,a,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact mul_div_cancel₀ _ p0
  let odd := pp.odd_of_ne_two (by omega)
  let e (i : ℕ) := 12*m i
  have total_e : total p e = 12*total p m := by simp only [total,moment,one_mul,e,Finset.mul_sum]
  have lattice : YangLattice p e := by
    refine ⟨⟨total p m,total_e⟩,?_⟩
    change (p:ℤ) ∣ ∑ i ∈ indices p, (i:ℤ)^2 * e i
    apply Finset.dvd_sum
    intro i _
    exact ⟨(i:ℤ)^2*12*a i,by dsimp [e,m]; ring⟩
  let u := rationalFunction p odd e lattice
  let Q := f^12/u
  have qo : HeckeRelation.OpenDivisible p (12*ℓ) Q := by
    intro w hw
    obtain ⟨b,hb⟩ := ord w hw
    refine ⟨b,?_⟩
    rw [order_scaled_quotient, rationalFunction_open_unit p odd e lattice w hw, sub_zero,hb]
    push_cast
    ring
  have loc : TranslationFactors p (12*ℓ) p pp.ne_zero Q := by
    apply scaled_translation_factors odd 12 f m lattice
    intro j away
    obtain ⟨hg,cls⟩ := representative_spec odd away
    rw [exponents_residue m hg cls,lift,residues (j+1) (Nat.succ_pos _) away]
  have c2 := (Nat.coprime_primes pp Nat.prime_two).mpr (show p≠2 by omega)
  have c3 := (Nat.coprime_primes pp Nat.prime_three).mpr (show p≠3 by omega)
  have cp : p.Coprime (12*ℓ) := ((c2.mul_right c2).mul_right c3).mul_right cop
  obtain ⟨h,t,ht,fac⟩ := rational_factor_of_translated_twelfth_root large lp.pos cp Q qo
    (translated_tower_root_of_factors p (12*ℓ) p (Nat.mul_pos (by decide) lp.pos) pp.pos Q qo loc)
  let v := primeCyclotomicCusp p 1
  have ou : v.ord (I u.val) = total p m := by
    have eqn := yang_cyclotomic_order large odd e lattice 1
    rw [total_e] at eqn
    exact (mul_right_inj' (by decide : (12:ℤ) ≠ 0)).mp eqn
  have oq := order_of_rational_factor v ℓ Q h t ht fac
  rw [order_scaled_quotient,ou] at oq
  have dl : (ℓ:ℤ) ∣ 12 := by rcases small with rfl|rfl <;> decide
  obtain ⟨b,hb⟩ := dl
  have div : (ℓ:ℤ) ∣ total p m := ⟨b*v.ord (I f.val)-v.ord (I h.val),by
    rw [mul_sub,← mul_assoc,← hb]
    change 12*v.ord (I f.val) - total p m = (ℓ:ℤ)*v.ord (I h.val) at oq
    linarith only [oq]⟩
  simpa only [total,moment,one_mul,Int.cast_sum,lift] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (total p m) ℓ).mpr div

end OggCES.J1.Yang
