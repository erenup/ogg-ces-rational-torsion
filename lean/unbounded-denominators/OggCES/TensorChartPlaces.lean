module

public import OggCES.GeometricOpenFiber
public import OggCES.ReciprocalNormDegree

/-! Closed points in a normalized chart after an algebraic extension of
the field of constants. The scalar extension is the actual tensor product. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.TensorChartPlaces
open IsDedekindDomain
open scoped TensorProduct
variable (L A B : Type) [Field L] [CharZero L] [CommRing A] [IsDedekindDomain A] [Algebra ℚ A]
  [CommRing B] [IsDedekindDomain B] [Algebra L B]
  (e : L ⊗[ℚ] A ≃ₐ[L] B)

def inclusion : A →+* B := e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom


omit [IsDedekindDomain B] in
theorem inclusion_injective : Function.Injective (inclusion L A B e) :=
  e.injective.comp (Algebra.TensorProduct.includeRight_injective
    (R := ℚ) (A := L) (B := A) (algebraMap ℚ L).injective)

def fiber (I : Ideal A) : L ⊗[ℚ] (A ⧸ I) ≃ₐ[L] B ⧸ I.map (inclusion L A B e) := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := ℚ) L A L I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map _ = (I.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] L ⊗[ℚ] A).toRingHom).map e.toRingEquiv.toRingHom
  rw [Ideal.map_map]
  rfl

variable [Algebra A B] (square : inclusion L A B e = algebraMap A B)

omit [IsDedekindDomain A] [IsDedekindDomain B] in
include square in
theorem integral [Algebra.IsIntegral ℚ L] : Algebra.IsIntegral A B := by
  constructor
  intro b
  obtain ⟨t,rfl⟩ := e.surjective b
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | tmul c a =>
    have hc := IsIntegral.map_of_comp_eq (algebraMap ℚ A) (algebraMap L B) (Subsingleton.elim _ _)
      (Algebra.IsIntegral.isIntegral (R := ℚ) c)
    have ht : e (c ⊗ₜ[ℚ] a) = algebraMap L B c * algebraMap A B a := by
      rw [← square]
      change e (c ⊗ₜ[ℚ] a) = algebraMap L B c * e (1 ⊗ₜ[ℚ] a)
      rw [← Algebra.smul_def,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ht]
    exact hc.mul (isIntegral_algebraMap : IsIntegral A (algebraMap A B a))

include square in
theorem unramified [Algebra.FiniteType ℚ A] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    [w.asIdeal.LiesOver v.asIdeal] : w.asIdeal.ramificationIdx A = 1 := by
  let I := v.asIdeal
  let : I.IsMaximal := v.isMaximal
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : FiniteDimensional ℚ (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℚ _
  let : Algebra.FormallyUnramified ℚ (A ⧸ I) := Algebra.FormallyUnramified.of_isSeparable _ _
  let : IsReduced (L ⊗[ℚ] (A ⧸ I)) := Algebra.FormallyUnramified.isReduced_of_field L _
  have red : (I.map (algebraMap A B)).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    rw [← square]
    exact isReduced_of_injective (fiber L A B e I).symm (fiber L A B e I).symm.injective
  have nz : I.map (algebraMap A B) ≠ ⊥ := by
    intro h
    apply v.ne_bot
    exact le_bot_iff.mp ((Ideal.map_eq_bot_iff_le_ker _).mp h |>.trans ((RingHom.injective_iff_ker_eq_bot _).mp (square ▸ inclusion_injective L A B e)).le)
  have sq : Squarefree (I.map (algebraMap A B)) := by
    apply _root_.IsRadical.squarefree nz
    intro n J h
    apply Ideal.dvd_iff_le.mpr
    exact fun a ha ↦ red ⟨n,Ideal.dvd_iff_le.mp h (Ideal.pow_mem_pow ha _)⟩
  let : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr (square ▸ inclusion_injective L A B e)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  apply Ideal.ramificationIdx'_spec
  · rw [pow_one,Ideal.map_le_iff_le_comap]
    exact (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)).le
  · intro le
    apply w.isPrime.ne_top
    apply Ideal.isUnit_iff.mp
    apply sq w.asIdeal
    apply Ideal.dvd_iff_le.mpr
    simpa only [show (1:ℕ)+1=2 from rfl,pow_two] using le

include square in
theorem exists_above [Algebra.IsIntegral ℚ L] (v : HeightOneSpectrum A) :
    ∃ w : HeightOneSpectrum B, w.asIdeal.LiesOver v.asIdeal := by
  let := integral L A B e square
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr (square ▸ inclusion_injective L A B e)
  obtain ⟨J,p,hOver⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) v.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (square ▸ inclusion_injective L A B e)]; exact bot_le)
  let : J.IsPrime := p
  let : J.LiesOver v.asIdeal := ⟨hOver.symm⟩
  let : v.asIdeal.IsMaximal := v.isMaximal
  exact ⟨⟨J,p,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩,inferInstanceAs (J.LiesOver v.asIdeal)⟩

end OggCES.J0.TensorChartPlaces
