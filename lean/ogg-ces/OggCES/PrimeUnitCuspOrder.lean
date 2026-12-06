import OggCES.CuspidalFourierCoordinates

/-! # Exact divisibility of the cusp order of rational units at prime level -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve CompactWeil CompactChart CompactHecke NormalizedCharts
  FourierGalois IntegralFourier FourierDivisor CubicDescent

attribute [local instance] CompactChart.fieldAlgebra

private theorem cycle_boundary_at_prime (p : ℕ) [NeZero p] (f : Functions p)
    (unit : openDivisor (NeZero.ne p) f=0)
    {D : Divisor.degZero (K:=Constants) (F:=modularFunctionFieldBar p)}
    (cycle : D.val=baseChangedCycle p (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f)) :
    D∈Cuspidal.geometricDivisors p := by
  let B := RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f
  have bd : B∈boundary ℚ p (NeZero.ne p) :=
    AddMonoidHom.mem_ker.mpr ((principal_open (Nat.pos_of_ne_zero (NeZero.ne p)) f).trans unit)
  have pb : geometricWeil p (baseChangedCycle p B) = pullback Constants p (NeZero.ne p) B :=
    (geometricWeil p).apply_symm_apply _
  exact (geometricWeil_boundary_iff p D.val).mp
    ((congrArg (geometricWeil p) cycle).trans pb ▸ (pullback_boundary_iff p (NeZero.ne p) B).mpr bd)

private theorem principal_cycle_class_zero (p : ℕ) [NeZero p] (f : Functions p) :
    toClass (Nat.pos_of_ne_zero (NeZero.ne p)) (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f)=0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [← principal_range (Nat.pos_of_ne_zero (NeZero.ne p))]
  exact ⟨f,rfl⟩

private theorem geometric_cycle_principal_of_class (p : ℕ) [NeZero p]
    {D : Divisor.degZero (K:=Constants) (F:=modularFunctionFieldBar p)}
    (zero : (jacobianEquiv p (Pic0.mk D)).val = 0) : Divisor.IsPrincipal D.val := by
  apply (Pic0.mk_eq_zero_iff D).mp
  apply (jacobianEquiv p).injective
  rw [map_zero]
  exact Subtype.ext zero

section PlaceOrders

attribute [local instance 999999] ModularCurve.instAlgebraIntermediateFieldLaurent

private theorem cycle_order_at {p : ℕ} [NeZero p] (f : Functions p)
    (v : Place Constants (modularFunctionFieldBar p)) (n : ℤ)
    (hv : v.ord (rationalFunctionHom (modularFunctionFieldFull p) (RationalFourier.fieldEquiv p f.toMul.val))=n) :
    baseChangedCycle p (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f) v=n :=
  (baseChangedCycle_fourier_principal p f v).trans hv

private theorem principal_cycle_infty (p : ℕ) [NeZero p] (f : Functions p) :
    baseChangedCycle p (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f) (cuspInftyBar p)=cuspOrder f :=
  cycle_order_at f (cuspInftyBar p) _ (cuspInfty_order_fourier p f)

end PlaceOrders

private theorem principal_cycle_is_principal (p : ℕ) [NeZero p] (f : Functions p)
    {D : Divisor.degZero (K:=Constants) (F:=modularFunctionFieldBar p)}
    (mk : (jacobianEquiv p (Pic0.mk D)).val = classPullback p (NeZero.ne p)
      (toClass (Nat.pos_of_ne_zero (NeZero.ne p)) (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f))) : Divisor.IsPrincipal D.val := by
  apply geometric_cycle_principal_of_class
  rw [mk,principal_cycle_class_zero,map_zero]

private theorem order_dvd_of_cycle (p : ℕ) [Fact p.Prime] (f : Functions p)
    (unit : openDivisor (NeZero.ne p) f=0)
    {D : Divisor.degZero (K:=Constants) (F:=modularFunctionFieldBar p)}
    (cycle : D.val=baseChangedCycle p (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f))
    (pri : Divisor.IsPrincipal D.val) : (eisensteinNumerator p:ℤ) ∣ cuspOrder f := by
  have dvd := Cuspidal.eisensteinNumerator_dvd_principal_cuspCoeff p
    (cycle_boundary_at_prime p f unit cycle) pri
  have e := (DFunLike.congr_fun cycle (cuspInftyBar p)).trans (principal_cycle_infty p f)
  exact e ▸ dvd

/-- At prime level the width-one order of every rational modular unit is
divisible by the exact order (p−1)/gcd(p−1,12) of the cusp difference. -/
theorem eisensteinNumerator_dvd_cuspOrder (p : ℕ) [Fact p.Prime] (f : Functions p)
    (unit : openDivisor (NeZero.ne p) f=0) : (eisensteinNumerator p:ℤ) ∣ cuspOrder f := by
  obtain ⟨D,cycle,mk⟩ := fixedPoint_of_cycle p (RationalLevel.principal (Nat.pos_of_ne_zero (NeZero.ne p)) f)
    (principal_deg (Nat.pos_of_ne_zero (NeZero.ne p)) f)
  exact order_dvd_of_cycle p f unit cycle (principal_cycle_is_principal p f mk)

end OggCES.J0.UpstreamModular

