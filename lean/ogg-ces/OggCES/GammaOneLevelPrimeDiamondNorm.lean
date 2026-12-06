import OggCES.GammaOneLevelPrimaryQuotient
import OggCES.GammaOneHeckeResidues
import OggCES.GammaOneYangIndependence

/-! # The diamond norm of an open-divisible function at prime level -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation
variable (p : ℕ) [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "E" => x1FunctionFieldBar p
local notation "C" => AlgebraicClosure ℚ
local notation "ι" => rationalFunctionHom F

/-- The product over the full unit group. Both representatives of each
projective diamond are included. -/
def fullDiamondProduct (f : Fˣ) : Fˣ := ∏ a : (ZMod p)ˣ, translate p a⁻¹ f

private def evalDivisor (w : GeometricPlace p) : GeometricDegreeZero p →+ ℤ where
  toFun D := D.val w
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The full diamond product of any function with p-divisible open divisor
is a rational modular unit times a rational p-th power on the same curve. -/
theorem fullDiamondProduct_factor (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    ∃ u h : Fˣ, (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) ∧
      fullDiamondProduct p f = u*h^p := by
  classical
  obtain ⟨D,fixed,openD⟩ := exists_divided_interior_divisor p f.ne_zero div
  let x : rationalJOne p := ⟨Pic0.mk D,fun σ => by
    change arithmeticGalois F σ • Pic0.mk D = Pic0.mk D
    rw [SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (fixed σ))⟩
  have pD : Pic0.mk (p • D) = (p • x).val := map_nsmul (QuotientAddGroup.mk' _) p D
  have cusp : p • x ∈ rationalCuspidalClasses p := by
    apply (mem_rationalCuspidalClasses_iff p (p • x) (p • D)
      (fun σ => by change _ • (p • D.val) = p • D.val; rw [smul_comm,fixed σ]) pD).mpr
    refine ⟨f.val,f.ne_zero,fun w hw => ?_⟩
    change (p • D.val) w = _
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using openD w hw
  have torsP := ((rational_le_geometric p).trans (prime_geometricCuspidalClasses_le_torsion large)) cusp
  obtain ⟨m,mp,kill⟩ := ((AddCommGroup.mem_torsion _).mp torsP).exists_nsmul_eq_zero
  have torsX : x ∈ AddCommGroup.torsion (rationalJOne p) :=
    (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨m*p,mul_pos mp (Fact.out : p.Prime).pos,(mul_smul m p x).trans kill⟩)
  obtain ⟨y,cy,trace⟩ := rational_diamond_trace_cuspidal p large x torsX
  let D' (a : (ZMod p)ˣ) := SemilinearAut.degZeroSMulHom (Diamond.pointAction p a) D
  let B := ∑ a : (ZMod p)ˣ, D' a
  have rep : Pic0.mk B = y.val := by
    rw [trace]
    change (QuotientAddGroup.mk' _) (∑ a : (ZMod p)ˣ, D' a) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => (SemilinearAut.pic0_smul_mk (Diamond.pointAction p a) D).symm)
  have bf (σ : GaloisGroup) : arithmeticGalois F σ • B.val = B.val := by
    have e : B.val = ∑ a : (ZMod p)ˣ, (D' a).val := map_sum (GeometricDegreeZero p).subtype _ _
    rw [e,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change arithmeticGalois F σ • (Diamond.pointAction p a • D.val) = _
    rw [← mul_smul,(Diamond.galois_commutes p σ a).eq,mul_smul,fixed σ]
    rfl
  have ord (w : GeometricPlace p) (hw : 0 ≤ w.ord (geometricJ p)) :
      w.ord (ι (fullDiamondProduct p f).val) = (p : ℤ)*B.val w := by
    change Yang.geometricOrderHom w (.ofMul (∏ a : (ZMod p)ˣ, translate p a⁻¹ f)) =
      (p : ℤ)*evalDivisor p w (∑ a : (ZMod p)ˣ, D' a)
    rw [ofMul_prod,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change w.ord (ι (Diamond.pullback p a⁻¹ f.val)) = (p : ℤ)*(Diamond.pointAction p a • D.val) w
    rw [Diamond.order_pullback,SemilinearAut.divisor_smul_apply,
      ← show Diamond.pointAction p a⁻¹ = (Diamond.pointAction p a)⁻¹ from (Diamond.pointActionHom p).map_inv a]
    exact (openD _ ((Diamond.order_j p a⁻¹ w).symm ▸ hw)).symm
  obtain ⟨h,nh,dh⟩ := (mem_rationalCuspidalClasses_iff p y B bf rep).mp cy
  let H := Units.mk0 h nh
  let u := fullDiamondProduct p f/H^p
  refine ⟨u,H,fun w hw => ?_,(div_mul_cancel (fullDiamondProduct p f) (H^p)).symm⟩
  change Yang.geometricOrderHom w (.ofMul (fullDiamondProduct p f/H^p)) = 0
  rw [ofMul_div,ofMul_pow,map_sub,map_nsmul,nsmul_eq_mul]
  change w.ord (ι (fullDiamondProduct p f).val) - (p : ℤ)*w.ord (ι h) = 0
  rw [ord w hw,dh w hw,sub_self]

end OggCES.J1.Cuspidal

