import OggCES.PrimeUnitCuspOrder
import OggCES.SharpEtaFourier
import OggCES.CubicCorrectionDescent

/-! # Primitivity of the sharp eta unit modulo rational constants -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open ModularCurve IntegralFourier FourierDivisor CubicDescent PadicDisc UpstreamModular

/-- Rational constants have width-one order zero. -/
theorem rational_constant_cuspOrder (N : ℕ) (c : ℚˣ) :
    cuspOrder (Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c))=0 := by
  change (JFourier.asLaurent ℂ ((c.val:ℚ):K)).order = 0
  rw [map_ratCast,← map_ratCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ) c.val,HahnSeries.order_C]

/-- A prime-level unit of cusp order minus the Eisenstein numerator is
primitive among rational functions modulo rational constants. -/
theorem primitive_of_sharp_order {p : ℕ} [Fact p.Prime] [NeZero p] (f : Functions p)
    (unit : openDivisor (NeZero.ne p) f=0) (ord : cuspOrder f= -(eisensteinNumerator p:ℤ))
    (n : ℕ) (hn : 2≤n) (c : ℚˣ) (h : Functions p) :
    f ≠ Additive.ofMul (Units.map (algebraMap ℚ (jField p)).toMonoidHom c) + n • h := by
  intro eqn
  have dv := congrArg (openDivisor (NeZero.ne p)) eqn
  rw [unit,map_add,map_nsmul,rational_constant_open_divisor (NeZero.pos p),zero_add] at dv
  have du : openDivisor (NeZero.ne p) h=0 := by
    apply IsAddTorsionFree.nsmul_right_injective (n:=n) (by omega)
    simpa using dv.symm
  obtain ⟨m,hm⟩ := eisensteinNumerator_dvd_cuspOrder p h du
  have co := congrArg (cuspOrderHom p) eqn
  rw [map_add,map_nsmul] at co
  change cuspOrder f = cuspOrder (Additive.ofMul (Units.map (algebraMap ℚ (jField p)).toMonoidHom c)) +
    n • cuspOrder h at co
  rw [rational_constant_cuspOrder,zero_add,nsmul_eq_mul,ord,hm] at co
  have nz : eisensteinNumerator p≠0 := by
    intro e
    have ident := sharpIndex_mul_eisensteinNumerator p
    rw [e,mul_zero] at ident
    have := (Fact.out : p.Prime).one_lt
    omega
  have cancel : (eisensteinNumerator p:ℤ)*((n:ℤ)*(-m)) = (eisensteinNumerator p:ℤ)*1 := by
    linear_combination co
  have eqone := mul_left_cancel₀ (by exact_mod_cast nz : (eisensteinNumerator p:ℤ) ≠ 0) cancel
  have dn : n∣1 := Int.natCast_dvd_natCast.mp ⟨-m,eqone.symm⟩
  have := Nat.dvd_one.mp dn
  omega

/-- The actual sharp eta quotient gives a primitive unit of zero binary
Euler pattern at every prime level. -/
theorem primitive_sharp_eta_unit (p : ℕ) [Fact p.Prime] [NeZero p] :
    ∃ f : Functions p, RationalUnit.RepresentsUnit f (sharpUnitFun p) ∧
      openDivisor (NeZero.ne p) f=0 ∧ rationalFourierPattern 2 p f=0 ∧
      ∀ (n : ℕ), 2≤n → ∀ (c : ℚˣ) (h : Functions p),
        f ≠ Additive.ofMul (Units.map (algebraMap ℚ (jField p)).toMonoidHom c) + n • h := by
  obtain ⟨f,rep,unit,ord,pattern⟩ := rational_sharp_eta_unit (NeZero.pos p) (dvd_refl p)
  exact ⟨f,rep,unit,pattern,primitive_of_sharp_order f unit ord⟩

end OggCES.J0.DyadicCharacter

