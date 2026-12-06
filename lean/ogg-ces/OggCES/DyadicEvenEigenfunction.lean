import OggCES.DyadicInertEigenCorrection
import OggCES.DyadicEtaTwistArithmetic
import OggCES.DyadicEllipticOrbit
import OggCES.DyadicEllipticLevelCriterion

/-! # Rational eigenfunctions with even analytic orders at odd levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup CongruenceFourier IntegralFourier FourierDivisor CubicCharacter
  CubicDescent UpperHalfPlane TernaryUnits WithZero

/-- Manuscript Lemma rateig. A nonzero rational-coefficient congruence
function whose two-power is Γ₀(N)-invariant and whose analytic orders are
even is a rational function with even analytic orders times a member of
E₃(N). The equality holds in the actual arithmetic function tower. -/
theorem even_dyadic_eigenfunction_is_eta_twist {N k : ℕ} (np : 0 < N) (odd : Odd N)
    (x : tower) (nx : x≠0) (rat : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val=x.val)
    (fixed : x^(2^k) ∈ slashFixed (Gamma0 N))
    (even : ∀ z : ℍ, (2:ℤ) ∣ -log (towerValuation z x)) :
    ∃ (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d=0) (f : Functions N),
      InteriorMultiple 2 f ∧ x = fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value := by
  obtain ⟨t,lev,b,F,hb,fac,ord⟩ := dyadic_rational_eigenfunction np odd x nx rat fixed
  have wt {s : ℕ} (dv : s ∣ N) : ∑ d ∈ N.divisors, pair 1 s d = 0 :=
    pair_sum (Nat.mem_divisors.mpr ⟨one_dvd _,np.ne'⟩) (Nat.mem_divisors.mpr ⟨dv,np.ne'⟩)
  suffices pure : ∃ (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d=0) (f : Functions N),
      x = fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value by
    obtain ⟨c,w,f,h⟩ := pure
    refine ⟨c,w,f,fun z ↦ ?_,h⟩
    have e := even z
    rwa [h,map_mul,twistGenerator_valuation,mul_one] at e
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · refine ⟨pair 1 t,wt lev,F,?_⟩
    change x = fieldEmbedding N F.toMul.val * (etaAtDivisor np odd lev).value
    simpa only [characterRepresentative,pow_zero,one_mul] using fac
  have no : ¬∃ d : ZMod N, d^2 = -1 := by
    rintro ⟨d,hd⟩
    obtain ⟨z,g,fix,_,j,der⟩ := elliptic_point_of_root np hd
    have atF := even_order_at_fixed_point g z fix der _ F.toMul.ne_zero
    have atX := even z
    have diff := ord z
    rw [if_pos j] at diff
    omega
  have nf : ¬4 ∣ N := by obtain ⟨k,hk⟩ := odd; omega
  have bad : ¬∀ p, p.Prime → p ∣ N → p%4≠3 := fun h ↦ no ((root_neg_one_level_iff np).mpr ⟨nf,h⟩)
  push Not at bad
  obtain ⟨p,_,lp,hp⟩ := bad
  have inert : (p:ZMod 4) = -1 := by apply ZMod.val_injective; simpa using hp
  obtain ⟨v,hv⟩ := gammaThree_over_eta_square np odd lp inert
  let a := pair 1 t
  let d := pair 1 p
  have wa := wt lev
  have wd := wt lp
  let e := (etaAtDivisor np odd lp).value
  have ne : e ≠ 0 := by simpa only [characterRepresentative,pow_zero,one_mul] using characterRepresentative_nonzero np odd lp 0
  refine ⟨a+(d+d),twistWeight_add wa (twistWeight_add wd wd),F+v,?_⟩
  rw [twistGenerator_add np odd a (d+d) wa (twistWeight_add wd wd),twistGenerator_add np odd d d wd wd]
  change x = fieldEmbedding N (F.toMul.val*v.toMul.val) * ((etaAtDivisor np odd lev).value*(e*e))
  rw [map_mul,hv,fac]
  change fieldEmbedding N F.toMul.val * (gammaThreeTower^1 * _) =
    (fieldEmbedding N F.toMul.val * (gammaThreeTower / e^2)) * ((etaAtDivisor np odd lev).value*(e*e))
  field_simp [ne]

end OggCES.J0.DyadicCharacter

