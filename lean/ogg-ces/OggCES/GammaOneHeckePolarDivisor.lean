import OggCES.GammaOneHeckePolarOrder
import OggCES.GammaOneHeckeEffectivity
import OggCES.GammaOneHeckeLocality

/-! # Hecke acts by r+1 on the complete polar divisor of j -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

private theorem coord_ne_zero (N : ℕ) [NeZero N] : rationalCoordinate N ≠ 0 := by
  intro h
  exact geometricJ_ne_zero N ((rationalCoordinate_geometric N).symm.trans (by rw [h,map_zero]))

private def coordDiv (N : ℕ) [NeZero N] : GeometricDegreeZero N :=
  (exists_invariant_principal N (coord_ne_zero N)).choose

private theorem coordDiv_apply (v : GeometricPlace N) : (coordDiv N).val v = v.ord (geometricJ N) := by
  rw [← rationalCoordinate_geometric]
  exact (exists_invariant_principal N (coord_ne_zero N)).choose_spec.2.2 v

/-- Each geometric cusp occurs with its pole multiplicity for the j-map. -/
def jPoleDivisor (N : ℕ) [NeZero N] : Divisor C (x1FunctionFieldBar N) :=
  (coordDiv N).val.mapRange (fun z ↦ max (-z) 0) (by simp)

theorem jPoleDivisor_apply (v : GeometricPlace N) : jPoleDivisor N v = max (-v.ord (geometricJ N)) 0 := by
  rw [jPoleDivisor,Finsupp.mapRange_apply,coordDiv_apply]

theorem jPoleDivisor_diamond (d : (ZMod N)ˣ) : (Diamond.pointAction N d)⁻¹ • jPoleDivisor N = jPoleDivisor N := by
  ext v
  rw [SemilinearAut.divisor_smul_apply,inv_inv,jPoleDivisor_apply,Diamond.order_j,jPoleDivisor_apply]

theorem jPoleDivisor_galois (σ : GaloisGroup) : arithmeticGalois F σ • jPoleDivisor N = jPoleDivisor N := by
  let inv := (exists_invariant_principal N (coord_ne_zero N)).choose_spec.2.1 σ
  change arithmeticGalois F σ • (coordDiv N).val = (coordDiv N).val at inv
  ext v
  have e := DFunLike.congr_fun inv v
  rw [SemilinearAut.divisor_smul_apply] at e
  rw [SemilinearAut.divisor_smul_apply,jPoleDivisor,Finsupp.mapRange_apply,Finsupp.mapRange_apply,e]

/-- The correspondence preserves the full polar divisor with every cusp weighted by its width. -/
theorem hecke_jPoleDivisor (good : r.Coprime N) : onGeometricDivisors N r (jPoleDivisor N) = (r+1) • jPoleDivisor N := by
  let T := onGeometricDivisors N r
  let D := (coordDiv N).val
  let P := jPoleDivisor N
  let a := Diamond.pointAction N (ZMod.unitOfCoprime r good)
  have fixed : a⁻¹ • D = D := by
    ext v
    rw [SemilinearAut.divisor_smul_apply,show a⁻¹⁻¹ = _ from inv_inv _]
    change (coordDiv N).val (Diamond.pointAction N _ • v) = (coordDiv N).val v
    rw [coordDiv_apply,Diamond.order_j,coordDiv_apply]
  have principal (v : GeometricPlace N) : T D v = v.ord (ι (onFunctions good (rationalCoordinate N))) := by
    have ord (w : GeometricPlace N) : D w = w.ord (ι (rationalCoordinate N)) := by
      rw [rationalCoordinate_geometric,show D w = _ from coordDiv_apply w]
    have eqn := onFunctions_divisor good (coord_ne_zero N) D ord v
    change T (a⁻¹ • D) v = _ at eqn
    rwa [fixed] at eqn
  have pos (v : GeometricPlace N) : 0 ≤ P v := le_max_right _ _ |>.trans (jPoleDivisor_apply v).ge
  have zeroPart (v : GeometricPlace N) : 0 ≤ (D+P) v := by
    change 0 ≤ ((coordDiv N).val + jPoleDivisor N) v
    rw [Finsupp.add_apply,coordDiv_apply,jPoleDivisor_apply]
    omega
  have diff (v : GeometricPlace N) : 0 ≤ (T P - (r+1) • P) v := by
    rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases pole : v.ord (geometricJ N) < 0
    · have z := onGeometricDivisors_nonneg (r := r) (D+P) zeroPart v
      change 0 ≤ T (D+P) v at z
      rw [map_add,Finsupp.add_apply,principal,onFunctions_coordinate_cusp_order good v pole] at z
      rw [show P v = -v.ord (geometricJ N) from (jPoleDivisor_apply v).trans (max_eq_left (by omega)),Nat.cast_add_one,mul_neg]
      omega
    · have pzero : P v = 0 := (jPoleDivisor_apply v).trans (max_eq_right (by omega))
      rw [pzero,mul_zero,sub_zero]
      exact onGeometricDivisors_nonneg P pos v
  have degree : Divisor.degree (T P - (r+1) • P) = 0 := by
    rw [map_sub,map_nsmul,show Divisor.degree (T P) = _ from degree_onGeometricDivisors good P,nsmul_eq_mul,sub_self]
  exact sub_eq_zero.mp (geometric_effective_degree_zero _ diff degree)

theorem theta_jPoleDivisor (good : r.Coprime N) : theta good (jPoleDivisor N) = 0 := by
  rw [theta_apply,jPoleDivisor_diamond,hecke_jPoleDivisor good,add_nsmul,one_nsmul]
  abel

end OggCES.J1.HeckeRelation

