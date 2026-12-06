import OggCES.OpenPlacePullReflection

/-! # The supported step of level induction on the rational modular function fields -/

section
noncomputable section
namespace OggCES.J0.PadicDisc

open IntegralFourier FourierDivisor TraceCongruence LargePrime

abbrev rationalFourierPattern (p N : ℕ) [Fact p.Prime] :
    Functions N →+ (ℕ → ZMod p) := (Weierstrass.pattern p).comp ((padic p).comp (fourier N))

theorem rationalFourierPattern_pull {p N r : ℕ} [Fact p.Prime] (hr : r.Prime) (dr : r ∣ N)
    (v : Functions (N/r)) (n : ℕ) :
    rationalFourierPattern p N (pull N r v) n = patternB r (rationalFourierPattern p (N/r) v) n := by
  let E (L : ℕ) := (padic p).comp (fourier L)
  have hp : (E N (pull N r v)).toMul = Units.map (Weierstrass.expandFrac p r hr.ne_zero).toMonoidHom
      (E (N/r) v).toMul := by
    apply Units.ext
    change specialize ℤ_[p] ((fourier N (pull N r v)).toMul : K) = _
    rw [fourier_pull hr.ne_zero dr]
    exact specialize_substitute p r hr.ne_zero _
  change EulerRoot.pattern p (Weierstrass.unitPart (E N (pull N r v)).toMul).val n = _
  rw [hp,Weierstrass.unitPart_expand]
  exact congrFun (EulerRoot.pattern_expand p r hr.ne_zero _ (Weierstrass.constant_unitPart _)) n

/-- Lower the level, reflecting open-divisor divisibility and retaining every
positive Fourier-pattern coefficient needed in the induction. -/
theorem descend_supported_rational_of_criteria {N ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hn : 0 < N) (hr : r.Prime) (dr : r ∣ N) (large : 5 ≤ ℓ) (u : Functions N)
    (divisor : Allowed (openDivisor hn.ne') ℓ u)
    (supported : ∀ n > 0, ¬r ∣ n → rationalFourierPattern ℓ N u n = 0) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd hn dr) hr.pos).ne') ℓ v ∧
      (∀ n > 0, rationalFourierPattern ℓ (N/r) v n = rationalFourierPattern ℓ N u (n*r)) ∧
      Splits (openDivisor hn.ne') ℓ (u - pull N r v) := by
  obtain ⟨v,c,b,e⟩ := units_factor_with_rational_scalar_of_criteria crit hn hr dr large u divisor supported
  let C : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)
  have zero : openDivisor hn.ne' C = 0 := rational_constant_open_divisor hn c
  have pat : rationalFourierPattern ℓ N C = 0 := rational_constant_pattern ℓ N c
  change u = C + pull N r v + ℓ • b at e
  obtain ⟨D,d⟩ := divisor
  have dv : Allowed (openDivisor hn.ne') ℓ (pull N r v) := by
    refine ⟨D-openDivisor hn.ne' b,?_⟩
    rw [e,map_add,map_add,map_nsmul,zero,zero_add] at d
    rw [smul_sub,← d,add_sub_cancel_right]
  refine ⟨v,CongruenceFourier.OpenPlace.allowed_of_pull hn hr.pos dr Fact.out large v dv,?_,C,b,zero,by rw [e]; abel⟩
  intro n _
  rw [e,map_add,map_add,map_nsmul]
  change _ = (rationalFourierPattern ℓ N C (n*r) + rationalFourierPattern ℓ N (pull N r v) (n*r))
    + ℓ • rationalFourierPattern ℓ N b (n*r)
  simp [pat,rationalFourierPattern_pull hr dr,patternB,Nat.mul_div_cancel n hr.pos,nsmul_eq_mul]

theorem descend_supported_rational (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : r.Prime) (dr : r ∣ N) (large : 5 ≤ ℓ) (u : Functions N)
    (divisor : Allowed (openDivisor hn.ne') ℓ u)
    (supported : ∀ n > 0, ¬r ∣ n → rationalFourierPattern ℓ N u n = 0) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd hn dr) hr.pos).ne') ℓ v ∧
      (∀ n > 0, rationalFourierPattern ℓ (N/r) v n = rationalFourierPattern ℓ N u (n*r)) ∧
      Splits (openDivisor hn.ne') ℓ (u - pull N r v) :=
  descend_supported_rational_of_criteria (.ofIntegerCDT ℓ cdt) hn hr dr large u divisor supported

end OggCES.J0.PadicDisc
