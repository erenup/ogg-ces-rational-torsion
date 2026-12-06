module
public import OggCES.GeometricOpenFiber
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! Normalized valuations on conjugate closed points of an algebraic
extension of an integrally closed affine curve. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.AlgebraicChartConjugacy
open IsDedekindDomain WithZero

variable (A B K E : Type) [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E]
  [Algebra A B] [Algebra K E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A K E]
  [Algebra.IsAlgebraic K E] [Algebra.IsIntegral A B]

theorem integral_order {R : Type} [CommRing R] [IsDedekindDomain R]
    (e : R ≃+* R) (w : HeightOneSpectrum R) (x : R) :
    (HeightOneSpectrum.equivOfRingEquiv e w).intValuation (e x) = w.intValuation x := by
  by_cases h : x = 0
  · simp [h]
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by simpa using e.injective.ne h),
    w.intValuation_eq_exp_neg_multiplicity h]
  congr 3
  apply multiplicity_eq_of_emultiplicity_eq
  apply emultiplicity_eq_emultiplicity_iff.mpr
  intro n
  change (w.asIdeal.comap e.symm)^n ∣ Ideal.span {e x} ↔ _
  rw [Ideal.comap_symm,← Ideal.map_pow,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
  exact Ideal.apply_mem_of_equiv_iff

/-- Rational coefficients of the divisor on a chart are constant on
all prolongations, including after any conjugation over the base field. -/
theorem valuation_conjugates (σ : Gal(E/K)) (w : HeightOneSpectrum B) (x : Eˣ)
    (d : HeightOneSpectrum A → ℤ)
    (hd : ∀ (v : HeightOneSpectrum A) (z : HeightOneSpectrum B), z.asIdeal.LiesOver v.asIdeal →
      -log (z.valuation E x.val) = d v) :
    -log (w.valuation E (σ x.val)) = -log (w.valuation E x.val) := by
  let : IsIntegralClosure B A E := IsIntegralClosure.of_isIntegrallyClosedIn
  let : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr <|
    Function.Injective.of_comp (f := algebraMap B E) (by
      rw [← RingHom.coe_comp,← IsScalarTower.algebraMap_eq A B E,IsScalarTower.algebraMap_eq A K E]
      exact (algebraMap K E).injective.comp (IsFractionRing.injective A K))
  let e : B ≃ₐ[A] B := galRestrict A K E B σ
  let perm := HeightOneSpectrum.equivOfRingEquiv e.toRingEquiv
  let z := perm.symm w
  let v := w.under A
  have wz : z.asIdeal.LiesOver v.asIdeal := by
    constructor
    ext r
    change (algebraMap A B r ∈ w.asIdeal) ↔ (e (algebraMap A B r) ∈ w.asIdeal)
    rw [e.commutes]
  have ww : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have reg (t : B) : (perm z).valuation E (σ (algebraMap B E t)) = z.valuation E (algebraMap B E t) := by
    rw [← algebraMap_galRestrict_apply A σ t,HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.valuation_of_algebraMap]
    exact integral_order e.toRingEquiv z t
  have ev (t : E) : (perm z).valuation E (σ t) = z.valuation E t := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective B t
    simp only [map_div₀,reg]
  rw [← perm.apply_symm_apply w,ev,hd v z wz,perm.apply_symm_apply,hd v w ww]

omit [Algebra.IsAlgebraic K E] [Algebra.IsIntegral A B] in
theorem unramified_valuation (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal] (unr : w.asIdeal.ramificationIdx A = 1) (x : K) :
    w.valuation E (algebraMap K E x) = v.valuation K x := by
  let : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr <|
    Function.Injective.of_comp (f := algebraMap B E) (by
      rw [← RingHom.coe_comp,← IsScalarTower.algebraMap_eq A B E,IsScalarTower.algebraMap_eq A K E]
      exact (algebraMap K E).injective.comp (IsFractionRing.injective A K))
  have reg (t : A) : w.valuation E (algebraMap K E (algebraMap A K t)) =
      v.valuation K (algebraMap A K t) := by
    have eqn := v.intValuation_liesOver w t
    rw [unr,pow_one] at eqn
    rw [← IsScalarTower.algebraMap_apply A K E,IsScalarTower.algebraMap_apply A B E,
      HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.valuation_of_algebraMap]
    exact eqn.symm
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  simp only [map_div₀,reg]

end OggCES.J0.AlgebraicChartConjugacy
