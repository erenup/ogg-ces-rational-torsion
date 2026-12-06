import OggCES.GammaZeroSignedDeltaNinth
import OggCES.GammaZeroSignedDivisorQuotient
import OggCES.GammaZeroSignedCuspThird
import OggCES.DyadicRationalTwist

/-! # The exact three-primary order in a squarefree cuspidal sign component -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular IntegralFourier

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "A" => Cuspidal.rationalDivisors N

private def orderAt (v : Place C E) : Functions N →+ ℤ :=
  AddMonoidHom.mk' (fun f => v.ord (RationalFourier.geometric N f.toMul.val)) (by
    intro a b
    change v.ord (RationalFourier.geometric N (a.toMul.val*b.toMul.val)) = _
    rw [map_mul,v.ord_mul ((map_ne_zero _).mpr a.toMul.ne_zero) ((map_ne_zero _).mpr b.toMul.ne_zero)])

private theorem ninth_of_principal (B : A) (f : Functions N) (principal : rationalDivisorClass N B = 0)
    (orders : ∀ v, orderAt N v f = 9 * B.val.val v) :
    ∃ (c : ℚˣ) (h : Functions N),
      f = .ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) + (9 : ℕ) • h := by
  let P := RationalFourier.fieldEquiv N
  let u := Units.map P.toMonoidHom f.toMul
  obtain ⟨c,h,_,fact⟩ := rational_twist_of_equivalent_geometric_divisors N B.val 0 B.property.2
    (fun _ => smul_zero _) (congrArg Subtype.val principal) 9 u 1 orders (fun w => by
      change w.ord (rationalFunctionHom _ 1) = (9:ℤ)*0
      rw [map_one,w.ord_one,mul_zero])
  refine ⟨c,.ofMul (Units.map P.symm.toMonoidHom h),?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  apply P.injective
  change P f.toMul.val = P ((c.val : jField N)*(P.symm h.val)^9)
  rw [map_mul,map_pow,P.apply_symm_apply,map_ratCast]
  exact fact.trans (by rw [Units.val_one,one_mul]; rfl)

set_option maxHeartbeats 1700000 in
/-- A nontrivial sign component of the rational cuspidal subgroup contains
a point of order 3^(k+1) exactly when 3^(k+2) divides its signed Euler product. -/
theorem signed_cuspidal_three_order_iff (level : Squarefree N) (e : ℕ → Bool)
    (negative : ∃ p ∈ N.primeFactors, e p=false) (k : ℕ) :
    (∃ x : rationalJZero N, x ∈ rationalCuspidalPoints N ∧
      x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val) ∧ addOrderOf x = 3^(k+1)) ↔
      (3:ℤ)^(k+2) ∣ ∏ p ∈ N.primeFactors, (1+primeSign e p*(p:ℤ)) := by
  classical
  let U : ℤ := ∏ p ∈ N.primeFactors, (1+primeSign e p*(p:ℤ))
  constructor
  · rintro ⟨x,cusp,signs,order⟩
    have kill : (3^(k+1) : ℕ) • x = 0 := order ▸ addOrderOf_nsmul_eq_zero x
    have odd := (show Odd (3:ℕ) by decide).pow (n:=k+1)
    have dU : (3:ℤ)^(k+1) ∣ U := by
      simpa only [order,Nat.cast_pow,Nat.cast_ofNat] using addOrderOf_dvd_iff_zsmul_eq_zero.mpr
        (signed_cuspidal_annihilator N level e x cusp odd kill signs)
    have d3 : (3:ℤ) ∣ U := (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans dU
    obtain ⟨m,hm⟩ := d3
    have dm : (3:ℤ)^(k+1) ∣ m := by
      simpa only [order,Nat.cast_pow,Nat.cast_ofNat] using addOrderOf_dvd_iff_zsmul_eq_zero.mpr
        (signed_cuspidal_annihilator_div_three N level e x cusp odd kill signs hm)
    obtain ⟨t,ht⟩ := dm
    refine ⟨t,?_⟩
    change U = _
    rw [hm,ht,pow_succ (3:ℤ) (k+1)]
    ring
  · intro divisible
    choose d zero atCusp allOrd using delta_divisor_fourier_orders N
    obtain ⟨B,formula,_,infty⟩ := signed_discriminant_divisor_from N level e negative d zero atCusp
    let n := 3^(k+2)
    have inf : (n:ℤ) ∣ B.val.val.val (cuspInftyBar N) := by
      rw [infty,Int.dvd_neg]
      exact_mod_cast divisible
    obtain ⟨D,multiple⟩ := signed_divisor_multiple_of_infinity N level (fun p => e p.val) B n (by dsimp [n]; positivity) inf
    let f : Functions N := ∑ j : N.divisors, divisorSign e j • Additive.ofMul (deltaFourier N j)
    let x := rationalDivisorClass N D.val
    let ev (v : Place C E) : A →+ ℤ :=
      { toFun := fun a => a.val.val v, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have dv (v : Place C E) : orderAt N v f = (n:ℤ) * ev v D.val := by
      have hm := congrArg (fun b => ev v (Subtype.val b)) multiple
      change (n:ℤ)*ev v D.val = ev v B.val at hm
      rw [hm,formula]
      simp only [f,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_zsmul,map_zsmul]
      exact congrArg (fun a : ℤ => divisorSign e j • a) (allOrd j v).symm
    have pat : RationalFourier.fourierPattern 3 N f = 0 := by
      change (RationalFourier.fourierPattern 3 N) (∑ j : N.divisors, _) = _
      simp only [map_sum,map_zsmul,deltaFourier_pattern,smul_zero,Finset.sum_const_zero]
    have kill : (3^(k+1) : ℕ) • x = 0 := by
      let H : A := (3^(k+1) : ℕ) • D.val
      have order (v : Place C E) : v.ord (RationalFourier.geometric N f.toMul.val) = 3*H.val.val v := by
        change orderAt N v f = 3*(((3^(k+1) : ℕ):ℤ)*ev v D.val)
        rw [dv]
        push_cast
        dsimp [n]
        ring
      obtain ⟨h,nh,principal⟩ := RationalFourier.principal_third_of_zero_pattern N H.val.val f.toMul order pat
      have cls : rationalDivisorClass N H = 0 := Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr
        ⟨RationalFourier.geometric N h,(map_ne_zero _).mpr nh,principal⟩)
      exact (map_nsmul (rationalDivisorClass N) _ D.val).symm.trans cls
    have prev : (3^k : ℕ) • x ≠ 0 := by
      intro killed
      let H : A := (3^k : ℕ) • D.val
      have cls : rationalDivisorClass N H = 0 := (map_nsmul (rationalDivisorClass N) _ D.val).trans killed
      have order (v : Place C E) : orderAt N v f = 9*H.val.val v := by
        change orderAt N v f = 9*(((3^k : ℕ):ℤ)*ev v D.val)
        rw [dv]
        dsimp [n]
        ring
      obtain ⟨c,h,eqn⟩ := ninth_of_principal N H f cls order
      exact (signed_delta_not_ninth N level e negative).2 c h eqn
    have mem : x ∈ rationalCuspidalPoints N := by
      rw [← rationalDivisorClass_range]
      exact ⟨D.val,rfl⟩
    refine ⟨x,mem,fun p => ?_,addOrderOf_eq_prime_pow prev kill⟩
    have action : rationalOperator N p x = rationalDivisorClass N (divisorOperator N p D.val) :=
      Subtype.ext (SemilinearAut.pic0_smul_mk (pointAction N p) D.val)
    rw [action,D.property p]
    cases h : e p.val <;> simp [OggCES.signHom,h,x]

end OggCES.J0.AtkinLehnerSigns

