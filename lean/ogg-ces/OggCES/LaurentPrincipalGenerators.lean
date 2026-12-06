import RationalModularFunctions

/-! # Rational generators of invariant principal divisors of Laurent function fields -/

noncomputable section
namespace OggCES.RationalCurveDivisors

open AlgebraicCurve ModularCurve
variable (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
local notation "C" => AlgebraicClosure ℚ
local notation "E" => laurentBaseChange C F₀

private theorem constant_coefficient_mul (c : C) (x : E) (i : ℤ) :
    ((algebraMap C E c * x : E) : LaurentSeries C).coeff i = c*(x : LaurentSeries C).coeff i := by
  change ((algebraMap C (LaurentSeries C) c) * (x : LaurentSeries C)).coeff i = _
  rw [algebraMap_laurentSeries_eq_single,HahnSeries.single_zero_mul_eq_smul,
    HahnSeries.coeff_smul,smul_eq_mul]

variable [curve : IsCurveOver (AlgebraicClosure ℚ) ↥(laurentBaseChange (AlgebraicClosure ℚ) F₀)]
  [finiteType : Algebra.EssFiniteType (AlgebraicClosure ℚ) ↥(laurentBaseChange (AlgebraicClosure ℚ) F₀)]
include curve finiteType

theorem equal_orders_constant_ratio {u v : E} (nu : u ≠ 0) (nv : v ≠ 0)
    (orders : ∀ P : Place C E, P.ord u = P.ord v) :
    ∃ c : C, c ≠ 0 ∧ u = algebraMap C E c * v := by
  obtain ⟨t,ht,fin,_⟩ := @IsCurveOver.exists_separating_transcendental C (↥E) _ _ _ _ finiteType curve
  have eqn (P : Place C E) : P.ord (u/v) = 0 := by
    rw [div_eq_mul_inv,P.ord_mul nu (inv_ne_zero nv),P.ord_inv,orders,add_neg_cancel]
  obtain ⟨c,hc⟩ := Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed t ht eqn
  refine ⟨c, ?_, (div_eq_iff nv).mp hc.symm⟩
  rintro rfl
  exact (div_ne_zero nu nv) (hc.symm.trans (map_zero _))

/-- A Galois-stable principal divisor has a generator in the original rational
Laurent field. The first nonzero coefficient removes the multiplicative ambiguity. -/
theorem principal_generator_over_rat (D : Divisor C E) (principal : Divisor.IsPrincipal D)
    (fixed : ∀ σ : Gal(C/ℚ), arithmeticGalois F₀ σ • D = D) :
    ∃ f : F₀, f ≠ 0 ∧ ∀ P : Place C E, D P = P.ord (rationalFunctionHom F₀ f) := by
  obtain ⟨g,ng,dg⟩ := principal
  let k := (g : LaurentSeries C).order
  let c := (g : LaurentSeries C).coeff k
  have nc : c ≠ 0 := fun z ↦ ng (Subtype.ext (HahnSeries.coeff_order_eq_zero.mp z))
  let u := algebraMap C E c⁻¹ * g
  have nu : u ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero nc)) ng
  have lead : (u : LaurentSeries C).coeff k = 1 := by
    rw [show u = _ from rfl,constant_coefficient_mul]
    exact inv_mul_cancel₀ nc
  have ord (P : Place C E) : D P = P.ord u := by
    rw [dg, show u = _ from rfl,P.ord_mul ((map_ne_zero _).mpr (inv_ne_zero nc)) ng,
      ConstantReduction.ord_algebraMap P (inv_ne_zero nc),zero_add]
  have fixedU (σ : Gal(C/ℚ)) : arithmeticGalois F₀ σ • u = u := by
    let s := arithmeticGalois F₀ σ
    have ns : s • u ≠ 0 := (map_ne_zero (SemilinearAut.toRingAut s)).mpr nu
    have same (P : Place C E) : P.ord (s • u) = P.ord u := by
      have e := SemilinearAut.ord_smul s (s⁻¹ • P) u
      rw [smul_inv_smul] at e
      rw [e, ← ord, ← ord, ← SemilinearAut.divisor_smul_apply, fixed σ]
    obtain ⟨a,_,ha⟩ := equal_orders_constant_ratio F₀ ns nu same
    have coeff : ((s • u : E) : LaurentSeries C).coeff k = 1 := by
      rw [coe_arithmeticGalois_smul,coeffMap_coeff,lead,map_one]
    rw [ha,constant_coefficient_mul,lead,mul_one] at coeff
    rw [coeff,map_one,one_mul] at ha
    exact ha
  obtain ⟨f,hf⟩ := (mem_range_rationalFunctionHom_iff F₀ u).mpr fixedU
  exact ⟨f,fun z ↦ nu (hf.symm.trans (z ▸ map_zero _)),fun P ↦ hf ▸ ord P⟩

end OggCES.RationalCurveDivisors

