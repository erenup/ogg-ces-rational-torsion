module

public import OggCES.FourierDivisorToDisc
public import OggCES.JFieldIdentification
public import Mathlib.RingTheory.PicardGroup

/-! Divisors on the affine Fourier normalization modulo principal divisors
and the Picard group of its coordinate ring. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.AffinePicard

open IsDedekindDomain FractionalIdeal WithZero
open scoped nonZeroDivisors

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

abbrev Div := HeightOneSpectrum R →₀ ℤ
abbrev Ideals := (FractionalIdeal R⁰ K)ˣ

/-- Prime exponents of an invertible fractional ideal. -/
def orders : Additive (Ideals R K) →+ Div R where
  toFun I := Finsupp.ofSupportFinite (fun v ↦ count K v I.toMul.val)
    (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I.toMul.val))
  map_zero' := by ext v; exact count_one K v
  map_add' I J := by ext v; exact count_mul K v I.toMul.ne_zero J.toMul.ne_zero

theorem orders_bijective : Function.Bijective (orders R K) := by
  constructor
  · intro I J h
    apply Additive.toMul.injective
    apply Units.ext
    rw [← finprod_heightOneSpectrum_factorization' (K := K) I.toMul.ne_zero,
      ← finprod_heightOneSpectrum_factorization' (K := K) J.toMul.ne_zero]
    apply finprod_congr
    intro v
    rw [show count K v I.toMul.val = count K v J.toMul.val from DFunLike.congr_fun h v]
  · intro d
    let I : FractionalIdeal R⁰ K := d.prod (fun v n ↦ (v.asIdeal : FractionalIdeal R⁰ K)^n)
    have hI : I ≠ 0 := Finsupp.prod_ne_zero_iff.mpr fun v _ ↦ zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
    refine ⟨Additive.ofMul (Units.mk0 I hI),?_⟩
    ext v
    exact count_finsuppProd K v d

def ordersEquiv : Additive (Ideals R K) ≃+ Div R :=
  AddEquiv.ofBijective (orders R K) (orders_bijective R K)

theorem count_span (v : HeightOneSpectrum R) (x : K) (hx : x ≠ 0) :
    count K v (spanSingleton R⁰ x) = -log (v.valuation K x) := by
  have base (a : R) (ha : a ≠ 0) : count K v (spanSingleton R⁰ (algebraMap R K a)) =
      -log (v.valuation K (algebraMap R K a)) := by
    rw [← coeIdeal_span_singleton, count_coeIdeal K v (by simpa using ha),
      v.valuation_of_algebraMap, v.intValuation_if_neg ha, log_exp,neg_neg]
  obtain ⟨a,b,hb,eqn⟩ := IsFractionRing.div_surjective R x
  have b₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hB : algebraMap R K b ≠ 0 := fun h ↦ b₀ (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have eqm : x * algebraMap R K b = algebraMap R K a := (eq_div_iff hB).mp eqn.symm
  have a₀ : a ≠ 0 := fun h ↦ (mul_ne_zero hx hB) (by simpa [h] using eqm)
  have e := congrArg (fun z : K ↦ count K v (spanSingleton R⁰ z)) eqm
  rw [map_mul,count_mul K v (spanSingleton_ne_zero_iff.mpr hx) (spanSingleton_ne_zero_iff.mpr hB),
    base b b₀,base a a₀,← eqm,map_mul,log_mul (by simpa using hx) (by simpa using hB)] at e
  omega

/-- The Picard class of a divisor obtained by taking its fractional ideal class. -/
def picardClass : Div R →+ Additive (CommRing.Pic R) :=
  (ClassGroup.equivPic R).toAdditive.toAddMonoidHom.comp
    ((ClassGroup.mk (R := R) K).toAdditive.comp (ordersEquiv R K).symm.toAddMonoidHom)

theorem picardClass_surjective : Function.Surjective (picardClass R K) := by
  have h : Function.Surjective (ClassGroup.mk (R := R) K) := fun x ↦
    ClassGroup.induction K (fun I ↦ ⟨I,rfl⟩) x
  exact (ClassGroup.equivPic R).surjective.comp (h.comp (ordersEquiv R K).symm.surjective)

theorem principal_iff (I : Ideals R K) :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [← (ClassGroup.equiv K).injective.eq_iff]
  simp only [ClassGroup.equiv_mk,canonicalEquiv_self,RingEquiv.coe_mulEquiv_refl,QuotientGroup.mk'_apply,
    map_one,QuotientGroup.eq_one_iff,MonoidHom.mem_range,Units.ext_iff,coe_toPrincipalIdeal,
    Units.coe_mapEquiv,MulEquiv.refl_apply]

theorem class_zero_iff (d : Div R) : picardClass R K d = 0 ↔
    ∃ x : Kˣ, ∀ v, d v = -log (v.valuation K x) := by
  let I := ((ordersEquiv R K).symm d).toMul
  have hi : orders R K (Additive.ofMul I) = d := (ordersEquiv R K).apply_symm_apply d
  change (ClassGroup.equivPic R) (ClassGroup.mk K I) = 1 ↔ _
  rw [map_eq_one_iff _ (ClassGroup.equivPic R).injective,principal_iff]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun v ↦ ?_⟩
    rw [← hi]
    change count K v I.val = _
    rw [← h,coe_toPrincipalIdeal]
    exact count_span R K v x x.ne_zero
  · rintro ⟨x,h⟩
    refine ⟨x,Additive.ofMul.injective ((orders_bijective R K).injective ?_)⟩
    rw [hi]
    ext v
    change count K v ((toPrincipalIdeal R K x).val) = d v
    rw [coe_toPrincipalIdeal]
    exact (count_span R K v x x.ne_zero).trans (h v).symm

section Fourier

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable {N : ℕ} (hN : N ≠ 0)

theorem functionHom_surjective : Function.Surjective (FourierDivisor.functionHom hN) := by
  intro x
  have h : x.val ∈ (IntegralFourier.jField N).map (JFourier.asLaurent ℚ) :=
    (JFourier.jField_image N hN).symm ▸ x.property
  obtain ⟨y,hy,he⟩ := h
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

/-- On the rational modular-equation chart, the kernel of the Picard class
map is exactly the divisor image of the project's level-N Fourier units. -/
theorem fourier_kernel :
    (picardClass (GlobalTate.affineRing ℚ N hN) (GlobalTate.field ℚ N hN)).ker =
      (FourierDivisor.openDivisor hN).range := by
  ext d
  rw [AddMonoidHom.mem_ker, class_zero_iff,AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := functionHom_surjective hN x.val
    have ny : y ≠ 0 := fun e ↦ x.ne_zero (hy ▸ (by simp [e]))
    refine ⟨Additive.ofMul (Units.mk0 y ny),?_⟩
    ext v
    change -log (v.valuation _ (FourierDivisor.functionHom hN y)) = d v
    rw [hy,hx v]
  · rintro ⟨u,rfl⟩
    exact ⟨Units.map (FourierDivisor.functionHom hN).toMonoidHom u.toMul,fun _ ↦ rfl⟩

/-- The open Fourier divisor quotient is the Picard group of the actual
coordinate ring of the normalized affine j-chart. -/
def fourierDivisorQuotient :
    (Div (GlobalTate.affineRing ℚ N hN) ⧸ (FourierDivisor.openDivisor hN).range) ≃+
      Additive (CommRing.Pic (GlobalTate.affineRing ℚ N hN)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (fourier_kernel hN).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (picardClass_surjective _ (GlobalTate.field ℚ N hN)))

end Fourier

end OggCES.J0.AffinePicard
