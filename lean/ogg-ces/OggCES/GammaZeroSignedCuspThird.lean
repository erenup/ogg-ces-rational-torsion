import OggCES.GammaZeroDeltaCubePattern
import OggCES.GammaZeroSignedCuspAnnihilator
import OggCES.GammaZeroSquarefreeCuspidalDivision

/-! # Dividing the signed discriminant relation by three on X₀(N) -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular IntegralFourier

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "A" => Cuspidal.rationalDivisors N

private def evalCuspDiv (v : Place C E) : A →+ ℤ where
  toFun d := d.val.val v
  map_zero' := rfl
  map_add' _ _ := rfl

private def fourierOrd (v : Place C E) : Functions N →+ ℤ where
  toFun f := v.ord (RationalFourier.geometric N f.toMul.val)
  map_zero' := by change v.ord (RationalFourier.geometric N 1) = 0; rw [map_one, v.ord_one]
  map_add' f g := by
    change v.ord (RationalFourier.geometric N (f.toMul.val*g.toMul.val)) = _
    rw [map_mul, v.ord_mul ((map_ne_zero _).mpr f.toMul.ne_zero) ((map_ne_zero _).mpr g.toMul.ne_zero)]

set_option maxHeartbeats 650000 in
/-- If the signed Euler product equals 3m, then m already annihilates every
odd-order rational cuspidal point in that sign component at squarefree level. -/
theorem signed_cuspidal_annihilator_div_three (level : Squarefree N) (e : ℕ → Bool)
    (x : rationalJZero N) (cusp : x ∈ rationalCuspidalPoints N)
    {t : ℕ} (odd : Odd t) (kill : t • x = 0)
    (signs : x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val))
    {m : ℤ} (factor : (∏ p ∈ N.primeFactors, (1+primeSign e p*(p : ℤ))) = 3*m) :
    m • x = 0 := by
  classical
  by_cases neg : ∃ p ∈ N.primeFactors, e p = false
  · choose d zero order allOrd using delta_divisor_fourier_orders N
    obtain ⟨B, formula, _, coeff⟩ := signed_discriminant_divisor_from N level e neg d zero order
    obtain ⟨D, rep⟩ := signed_representative N (fun p => e p.val) x cusp odd kill signs
    let S := OggCES.jointSignSubgroup (divisorOperator N) (fun p : exactPrimes N => e p.val)
    let : IsAddCyclic S := signed_divisors_cyclic N level _
    let ev (v : Place C E) := (evalCuspDiv N v).comp S.subtype
    let l := ev (cuspInftyBar N)
    let f : Functions N := ∑ k : N.divisors, divisorSign e k • Additive.ofMul (deltaFourier N k)
    have fOrd (v : Place C E) : fourierOrd N v f = ev v B := by
      change (fourierOrd N v) (∑ k : N.divisors, divisorSign e k • Additive.ofMul (deltaFourier N k)) =
        evalCuspDiv N v B.val
      rw [formula, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_zsmul, map_zsmul]
      exact congrArg (fun i : ℤ => divisorSign e k • i) (allOrd k v).symm
    have pzero : RationalFourier.fourierPattern 3 N f = 0 := by
      change (RationalFourier.fourierPattern 3 N) (∑ k : N.divisors, divisorSign e k • Additive.ofMul (deltaFourier N k)) = 0
      simp only [map_sum, map_zsmul, deltaFourier_pattern, smul_zero, Finset.sum_const_zero]
    let H : A := (-m) • D.val
    let g : Functions N := l D • f
    have eqCoeff : l B = -(3*m) := coeff.trans (congrArg Neg.neg factor)
    have gOrd (v : Place C E) : v.ord (RationalFourier.geometric N g.toMul.val) = 3*H.val.val v := by
      change fourierOrd N v (l D • f) = 3*evalCuspDiv N v ((-m) • D.val)
      have cross : (l D) • B = (l B) • D := (cyclic_evaluation_cross (G := ↥S) l B D).symm
      have relation := congrArg (ev v) cross
      simp only [map_zsmul, zsmul_eq_mul, Int.cast_id] at relation ⊢
      calc
        _ = l D * ev v B := congrArg (fun a : ℤ => l D * a) (fOrd v)
        _ = l B * ev v D := relation
        _ = -(3*m) * ev v D := congrArg (fun a : ℤ => a * ev v D) eqCoeff
        _ = 3 * (-m * ev v D) := by ring
    have pz : RationalFourier.fourierPattern 3 N g = 0 := by
      change (RationalFourier.fourierPattern 3 N) (l D • f) = 0
      exact (map_zsmul _ (l D) f).trans ((congrArg (fun y : ℕ → ZMod 3 => l D • y) pzero).trans (smul_zero _))
    obtain ⟨h, nh, principal⟩ := RationalFourier.principal_third_of_zero_pattern N H.val.val g.toMul gOrd pz
    have cls : rationalDivisorClass N H = 0 := Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr
      ⟨RationalFourier.geometric N h, (map_ne_zero _).mpr nh, principal⟩)
    have hsmul : rationalDivisorClass N H = -(m • x) := by
      change rationalDivisorClass N ((-m) • D.val) = _
      exact (map_zsmul _ (-m) D.val).trans ((congrArg (fun y : rationalJZero N => (-m) • y) rep).trans (neg_smul m x))
    exact neg_eq_zero.mp (hsmul.symm.trans cls)
  · have fixed (p : exactPrimes N) : rationalOperator N p x = x := by
      have plus : e p.val = true := by
        cases h : e p.val
        · exact (neg ⟨p, (Finset.mem_filter.mp p.property).1, h⟩).elim
        · rfl
      simpa only [plus, OggCES.signHom, if_true, AddMonoidHom.id_apply] using signs p
    rw [fixed_cuspidal_odd_eq_zero N level x cusp odd kill fixed, smul_zero]

/-- A nonzero three-primary cuspidal point at squarefree level forces nine
to divide the signed Euler product. -/
theorem nine_dvd_of_signed_three_cusp (level : Squarefree N) (e : ℕ → Bool) (x : rationalJZero N)
    (cusp : x ∈ rationalCuspidalPoints N) (primary : x ∈ AddCommGroup.primaryComponent (rationalJZero N) 3)
    (signs : x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val)) (nz : x ≠ 0) :
    (9 : ℤ) ∣ ∏ p ∈ N.primeFactors, (1+primeSign e p*(p : ℤ)) := by
  obtain ⟨p, hp, hd⟩ := exists_prime_of_signed_three_cusp N level e x cusp primary signs nz
  obtain ⟨m, hm⟩ := hd.trans (Finset.dvd_prod_of_mem (fun p => 1+primeSign e p*(p : ℤ)) hp)
  obtain ⟨k, killed⟩ := primary
  have ann := signed_cuspidal_annihilator_div_three N level e x cusp
    (show Odd (3^k : ℕ) from (show Odd (3 : ℕ) by decide).pow) killed signs hm
  obtain ⟨a, _, eqn⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (addOrderOf_dvd_of_nsmul_eq_zero killed)
  have dp : 3 ∣ addOrderOf x := by
    cases a with
    | zero => exact (nz (AddMonoid.addOrderOf_eq_one_iff.mp (eqn.trans (pow_zero 3)))).elim
    | succ b => rw [eqn]; exact dvd_pow_self 3 (Nat.succ_ne_zero b)
  have dm := (show (3 : ℤ) ∣ (addOrderOf x : ℤ) by exact_mod_cast dp).trans
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr ann)
  obtain ⟨r, hr⟩ := dm
  exact ⟨r, by rw [hm, hr]; ring⟩

/-- If nine does not divide the signed product, the corresponding
three-primary containment reduces to vanishing of rational order-three points. -/
theorem signed_three_test_of_not_nine (level : Squarefree N) (e : ℕ → Bool)
    (small : ¬(9 : ℤ) ∣ ∏ p ∈ N.primeFactors, (1+primeSign e p*(p : ℤ))) :
    signedThree N (fun p => e p.val) ≤ rationalCuspidalPoints N ↔
      ∀ x : rationalJZero N, (3 : ℕ) • x = 0 →
        x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val) → x = 0 := by
  have trivial {x : rationalJZero N} (h : x ∈ rationalCuspidalPoints N ⊓ signedThree N (fun p => e p.val)) :
      x = 0 := by
    by_contra hx
    exact small (nine_dvd_of_signed_three_cusp N level e x h.1 h.2.2 h.2.1 hx)
  constructor
  · intro full x k sign
    have mem : x ∈ signedThree N (fun p => e p.val) := ⟨sign, 1, by simpa only [pow_one] using k⟩
    exact trivial ⟨full mem, mem⟩
  · intro noPoints
    obtain ⟨g, hg, _, test⟩ := squarefree_signed_generator_test N level (fun p => e p.val)
    apply test.mpr
    refine ⟨fun x k sign => ?_, fun nz => (nz (trivial hg)).elim⟩
    rw [noPoints x k sign]
    exact (rationalCuspidalPoints N).zero_mem

end OggCES.J0.AtkinLehnerSigns

