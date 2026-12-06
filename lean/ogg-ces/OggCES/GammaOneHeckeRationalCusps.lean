import OggCES.GammaOneHeckeInfinity
import OggCES.GammaOneHeckeLocality
import OggCES.GammaOnePrincipalOrbits
import Theorems.Thm_AlgebraicCurve_Place_exists_forall_ord_eq_finset

/-! # Vanishing at the rational diamond translates of infinity -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "F" => x1FunctionField N
private local instance cuspCurve : IsCurveOver C ↥E := isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C N

/-- At infinity the coefficient of ΘD vanishes for every geometric divisor D.
Weak approximation tests this coefficient on geometric principal divisors.
Galois averaging and the Fourier branches then reduce the test to rational functions. -/
theorem theta_apply_infinity (good : r.Coprime N) (D : Divisor C E) :
    theta good D (infinityPlace N) = 0 := by
  classical
  let v := infinityPlace N
  let L := (Finsupp.applyAddHom v).comp (theta good)
  have invariant (σ : GaloisGroup) (A : Divisor C E) : L (arithmeticGalois F σ • A) = L A := by
    change theta good (arithmeticGalois F σ • A) v = theta good A v
    rw [theta_galois,SemilinearAut.divisor_smul_apply,← map_inv]
    exact congrArg (theta good A) (infinity_fixed N σ⁻¹)
  have rational (f : F) (nf : f ≠ 0) (A : Divisor C E)
      (ord : ∀ w : GeometricPlace N, A w = w.ord (rationalFunctionHom F f)) : L A = 0 := by
    let u := Units.mk0 f nf
    exact (quotient_divisor good u A ord v).trans (quotient_order_infinity good u)
  obtain ⟨S,loc⟩ := theta_finite_dependence good v
  obtain ⟨g,ng,approx⟩ := Place.exists_forall_ord_eq_finset S (fun w ↦ D w)
  obtain ⟨A,ordA,_⟩ := HasPrincipalDivisors.exists_divisor (K := C) g ng
  have zA : L A = 0 := zero_on_geometric_principal N L invariant rational ⟨g,ng,ordA⟩
  have z : L (D-A) = 0 := loc _ (fun w hw ↦ by rw [Finsupp.sub_apply,ordA w,approx w hw,sub_self])
  rw [map_sub,zA,sub_zero] at z
  exact z

/-- The same coefficient vanishes throughout the diamond orbit of infinity. -/
theorem theta_apply_diamond_infinity (good : r.Coprime N) (d : (ZMod N)ˣ) (D : Divisor C E) :
    theta good D (Diamond.pointAction N d • infinityPlace N) = 0 := by
  let a := Diamond.pointAction N d
  have eqn := theta_diamond good d (a⁻¹ • D)
  change theta good (a • (a⁻¹ • D)) = a • theta good (a⁻¹ • D) at eqn
  rw [smul_inv_smul] at eqn
  rw [eqn,SemilinearAut.divisor_smul_apply_smul,theta_apply_infinity]

/-- The rational Hecke quotient is a unit in the local ring at every diamond translate of infinity. -/
theorem quotient_order_diamond_infinity (good : r.Coprime N) (d : (ZMod N)ˣ) (f : Fˣ) :
    (Diamond.pointAction N d • infinityPlace N).ord (rationalFunctionHom F (quotient good f).val) = 0 := by
  obtain ⟨B,_,_,ord⟩ := exists_invariant_principal N f.ne_zero
  exact (quotient_divisor good f B.val ord _).symm.trans (theta_apply_diamond_infinity good d B.val)

end OggCES.J1.HeckeRelation

