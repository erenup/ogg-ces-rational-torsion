import OggCES.GammaOneGeometricHeckeNorm
import OggCES.GammaOneGoodReductionTorsion
import OggCES.GammaOneHeckeQuotient

/-! # The divisor of the Hecke quotient and its class on J₁(N) -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

/-- T applied to the inverse diamond translate, minus the identity and r
times that translate. This order of composition comes directly from the norm. -/
def theta (good : r.Coprime N) : Divisor C E →+ Divisor C E :=
  let t := DistribSMul.toAddMonoidHom (Divisor C E) (Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹
  (onGeometricDivisors N r).comp t - AddMonoidHom.id _ - r • t

theorem theta_apply (good : r.Coprime N) (D : Divisor C E) :
    let t := (Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹
    theta good D = onGeometricDivisors N r (t • D) - D - r • (t • D) := rfl

private def orderHom (v : GeometricPlace N) : Additive Fˣ →+ ℤ where
  toFun x := v.ord (ι x.toMul.val)
  map_zero' := by change v.ord (ι 1) = 0; rw [map_one,v.ord_one]
  map_add' x y := by
    change v.ord (ι (x.toMul.val*y.toMul.val)) = _
    rw [map_mul,v.ord_mul ((map_ne_zero ι).mpr x.toMul.ne_zero) ((map_ne_zero ι).mpr y.toMul.ne_zero)]

/-- The principal divisor of κᵣ(f) is Θᵣ(div f) on the full geometric curve. -/
theorem quotient_divisor (good : r.Coprime N) (f : Fˣ) (D : Divisor C E)
    (ord : ∀ v : GeometricPlace N, D v = v.ord (ι f.val)) (v : GeometricPlace N) :
    theta good D v = v.ord (ι (quotient good f).val) := by
  let d := ZMod.unitOfCoprime r good
  let g := translate N d f
  let t := (Diamond.pointAction N d)⁻¹
  have od : (t • D) v = (orderHom v) (.ofMul g) := by
    rw [SemilinearAut.divisor_smul_apply,show t⁻¹ = Diamond.pointAction N d from inv_inv _,ord]
    exact (Diamond.order_pullback N d f.val v).symm
  have ot : onGeometricDivisors N r (t • D) v =
      (orderHom v) (.ofMul (Units.map (onFunctions good) f)) :=
    onFunctions_divisor good f.ne_zero D ord v
  change (onGeometricDivisors N r (t • D) - D - r • (t • D)) v =
    (orderHom v) (.ofMul (Units.map (onFunctions good) f / (f*g^r)))
  rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,ot,od,show D v = (orderHom v) (.ofMul f) from ord v,
    ofMul_div,ofMul_mul,ofMul_pow,map_sub,map_add,map_nsmul]
  abel

/-- The degree-zero part of Θ, acting on actual geometric divisors. -/
def thetaDegreeZero (good : r.Coprime N) : GeometricDegreeZero N →+ GeometricDegreeZero N :=
  ((theta good).domRestrict _).codRestrict _ fun D ↦ by
    change Divisor.degree (theta good D.val) = 0
    rw [theta_apply,map_sub,map_sub,map_nsmul,degree_onGeometricDivisors good,
      SemilinearAut.degree_smul,Divisor.mem_degZero.mp D.property,mul_zero,nsmul_zero,sub_zero,sub_zero]

theorem class_theta (good : r.Coprime N) (D : GeometricDegreeZero N) :
    let t := (Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹
    Pic0.mk (thetaDegreeZero good D) =
      heckeOperatorOneBar N ⟨r,Fact.out⟩ (t • Pic0.mk D) - Pic0.mk D - r • (t • Pic0.mk D) := by
  let t := (Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹
  let B := SemilinearAut.degZeroSMulHom t D
  let A : GeometricDegreeZero N := ⟨onGeometricDivisors N r B.val,by
    rw [Divisor.mem_degZero,degree_onGeometricDivisors good,Divisor.mem_degZero.mp B.property,mul_zero]⟩
  have eqn : thetaDegreeZero good D = A-D-r • B := rfl
  have cB : Pic0.mk B = t • Pic0.mk D := rfl
  have cA : Pic0.mk A = heckeOperatorOneBar N ⟨r,Fact.out⟩ (Pic0.mk B) := class_onGeometricDivisors good B
  dsimp only
  change (QuotientAddGroup.mk' _) (thetaDegreeZero good D) = _
  rw [eqn,map_sub,map_sub,map_nsmul,show (QuotientAddGroup.mk' _) A = _ from cA,
    show (QuotientAddGroup.mk' _) B = _ from cB,cB]
  rfl

/-- On a rational m-torsion class, Θ vanishes whenever r does not divide m. -/
theorem class_theta_eq_zero (good : r.Coprime N) (D : GeometricDegreeZero N)
    (fixed : ∀ σ : GaloisGroup, arithmeticGalois F σ • D.val = D.val)
    {m : ℕ} (away : ¬ r ∣ m) (killed : m • Pic0.mk D = 0) :
    Pic0.mk (thetaDegreeZero good D) = 0 := by
  let d := ZMod.unitOfCoprime r good
  let t := Diamond.pointAction N d
  let P := Pic0.mk D
  have rat (σ : GaloisGroup) : arithmeticGalois F σ • P = P := by
    rw [show P = Pic0.mk D from rfl,SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (fixed σ))
  let Q : rationalJOne N := ⟨t⁻¹ • P,fun σ ↦ by
    change arithmeticGalois F σ • (t⁻¹ • P) = t⁻¹ • P
    rw [← mul_smul,(Diamond.galois_commutes N σ d).inv_right.eq,mul_smul,rat]⟩
  have killQ : m • Q.val = 0 := by
    change m • (t⁻¹ • P) = 0
    rw [smul_comm,show m • P = 0 from killed]
    exact (DistribSMul.toAddMonoidHom (JOne N) t⁻¹).map_zero
  have e := GoodReduction.hecke_on_rational_torsion good Q away killQ
  change heckeOperatorOneBar N ⟨r,Fact.out⟩ (t⁻¹ • P) = t • (t⁻¹ • P) + r • (t⁻¹ • P) at e
  rw [smul_inv_smul] at e
  rw [class_theta]
  change heckeOperatorOneBar N ⟨r,Fact.out⟩ (t⁻¹ • P) - P - r • (t⁻¹ • P) = 0
  rw [e]
  abel

end OggCES.J1.HeckeRelation

