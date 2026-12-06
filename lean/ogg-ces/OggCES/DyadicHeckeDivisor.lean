import OggCES.UpstreamHeckeCompatibility
import OggCES.RationalBoundaryManinDrinfeld
import OggCES.CompactFourierGeometricOrders

/-! # The half-divisor of the dyadic Hecke difference of an allowed function -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve NormalizedCharts CompactWeil CompactChart FourierGalois
open IntegralFourier FourierDivisor LargePrime CompactHecke
variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N
local notation "positive" => Nat.pos_of_ne_zero hn
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N

set_option backward.isDefEq.respectTransparency.types false in
/-- For an allowed function at an odd level, the quotient of its Hecke
norm by its cube has divisor twice a divisor representing (T₂-3)P.
Only the orders on the open curve are assumed to be even. -/
theorem dyadic_hecke_half_divisor (odd : ¬ 2 ∣ N) (f : Functions N)
    (allowed : Allowed (openDivisor hn) 2 f) :
    let t := HeckeAtPrime.theta 2 (AffineHecke.onFunctions N 2 hn Nat.prime_two.ne_zero) f
    ∃ (x : rationalJZero N) (E : Divisor.degZero (K := Constants) (F := ↥Fbar)),
      Pic0.mk E = heckeOperatorBar N ⟨2,Nat.prime_two⟩ x.val - 3 • x.val ∧
      ∀ v : Place Constants Fbar, v.ord (rationalFunctionHom F₀ (RationalFourier.fieldEquiv N t.toMul.val)) =
        2 * E.val v := by
  intro t
  let T := onDivisors hn Nat.prime_two.ne_zero
  let θ := HeckeAtPrime.theta 2 T
  obtain ⟨y,hy⟩ := allowed
  obtain ⟨d,hd,degreeD⟩ := lift_open_degree_zero positive y
  let b := 2 • d - RationalLevel.principal positive f
  have openB : toOpen positive b = 0 := by simp [b,hd,principal_open,hy]
  have degreeB : deg positive b = 0 := by simp [b,degreeD,principal_deg]
  have onB : θ b = 0 := sub_eq_zero.mpr (rational_boundary_hecke positive Nat.prime_two odd b degreeB openB)
  have factor : θ (RationalLevel.principal positive f) = 2 • θ d := by
    rw [show b = 2 • d - RationalLevel.principal positive f from rfl,map_sub,map_nsmul,sub_eq_zero] at onB
    exact onB.symm
  have divisor : RationalLevel.principal positive t = 2 • θ d := by
    dsimp only [t,HeckeAtPrime.theta_apply]
    rw [map_sub,map_nsmul,← principal_correspondence]
    exact factor
  have degreeE : deg positive (θ d) = 0 := by
    have zero := principal_deg positive t
    rw [divisor,map_nsmul,nsmul_eq_mul] at zero
    omega
  let a : degreeZeroClasses ℚ N hn := ⟨toClass positive d,⟨d,degreeD,rfl⟩⟩
  let x := (rationalJacobianEquiv N).symm a
  have hx : rationalJacobianEquiv N x = a := (rationalJacobianEquiv N).apply_symm_apply a
  obtain ⟨E,cycle,cls⟩ := fixedPoint_of_cycle N (θ d) degreeE
  refine ⟨x,E,?_,?_⟩
  · apply (jacobianEquiv N).injective
    apply Subtype.ext
    have tClass := rational_hecke_compatible N ⟨2,Nat.prime_two⟩ x
    rw [hx] at tClass
    have xClass : classPullback N hn a.val = (jacobianEquiv N x.val).val := by
      rw [← hx]
      exact congrArg Subtype.val (rationalJacobianEquiv_pull N x)
    have eqn : toClass positive (θ d) = classOp positive Nat.prime_two.ne_zero a.val - 3 • a.val := by
      change toClass positive (T d - 3 • d) = _
      rw [map_sub,map_nsmul]
      rfl
    rw [cls,show (QuotientAddGroup.mk' _) (θ d) = _ from eqn,map_sub,map_nsmul,← tClass,xClass,
      map_sub,map_nsmul]
    rfl
  · intro v
    have lift : baseChangedCycle N (RationalLevel.principal positive t) = 2 • E.val := by
      rw [divisor,cycle]
      change (geometricWeil N).symm ((pullback Constants N hn) (2 • θ d)) = _
      rw [map_nsmul,map_nsmul]
      rfl
    exact (baseChangedCycle_fourier_principal N t v).symm.trans
      ((DFunLike.congr_fun lift v).trans (by simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]))

end OggCES.J0.UpstreamModular
