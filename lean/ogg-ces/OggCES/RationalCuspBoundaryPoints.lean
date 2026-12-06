import OggCES.ComplexRationalCuspOrder
import OggCES.ComplexCuspFiber
import OggCES.ComplexCuspLocalRing
import OggCES.RationalBoundaryTorsion

/-! Closed boundary points over the rationals, via contraction of the
normalized complex cusp kernels and equality of rational Puiseux orders. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function AlgebraicGeometry NormalizedCharts CompactChart CompactWeil IsDedekindDomain
open GlobalTate FourierGalois FourierDivisor IntegralFourier
open scoped MatrixGroups TensorProduct
variable {N : ℕ} (hn : 0<N)
local instance ratioFieldConstants (k : Type) [Field k] [CharZero k] (n : ℕ) (nz : n≠0) :
    Algebra k (field k n nz) := (field k n nz).toSubalgebra.algebra
local notation "RR" => reciprocalChart ℚ N hn.ne'
local notation "RC" => reciprocalChart ℂ N hn.ne'
def rationalOrigin : RR := by
  let : Algebra ℚ (field ℚ N hn.ne') := (field ℚ N hn.ne').toSubalgebra.algebra
  exact normalizedCoordinate ℚ (parameter ℚ N hn.ne')⁻¹
local notation "tQ" => rationalOrigin hn
local notation "tC" => normalizedCoordinate ℂ (parameter ℂ N hn.ne')⁻¹
local notation "BD" => CompactHecke.BoundaryPoints hn

def rationalChartInclusion : RR →+* RC := TensorChartPlaces.inclusion ℂ RR RC (reciprocalChartEquiv ℂ N hn.ne')

theorem inclusion_value (a : RR) :
    (rationalChartInclusion hn a).val = rationalInclusion ℂ N hn.ne' a.val := inclusion_field true ℂ N hn.ne' a

theorem inverse_change : rationalChartInclusion hn tQ=tC := by
  apply Subtype.ext
  rw [inclusion_value]
  change rationalInclusion ℂ N hn.ne' (parameter ℚ N hn.ne')⁻¹ = (parameter ℂ N hn.ne')⁻¹
  rw [map_inv₀,parameter_change]

def rationalCuspMap (g : SL(2,ℤ)) : RR →+* ℂ := (specialization hn g).toRingHom.comp (rationalChartInclusion hn)

theorem cusp_kernel_coordinate (g : SL(2,ℤ)) : tQ∈RingHom.ker (rationalCuspMap hn g) := by
  change specialization hn g (rationalChartInclusion hn tQ) = 0
  rw [inverse_change,specialization_inverse]

def rationalPrime (g : SL(2,ℤ)) : HeightOneSpectrum RR :=
  ⟨RingHom.ker (rationalCuspMap hn g),RingHom.ker_isPrime _,fun e ↦ by
    let : Algebra ℚ (field ℚ N hn.ne') := (field ℚ N hn.ne').toSubalgebra.algebra
    have z := cusp_kernel_coordinate hn g
    rw [e,Ideal.mem_bot] at z
    exact (inv_ne_zero (parameter_ne_zero ℚ N hn.ne')) (congrArg Subtype.val z)⟩

def rationalBoundary (g : SL(2,ℤ)) : BD :=
  ⟨inversePoint ℚ N hn.ne' (rationalPrime hn g),
    (CompactWeil.boundary_iff ℚ N hn.ne' _).mpr (cusp_kernel_coordinate hn g)⟩

theorem rationalBoundary_denominator [NeZero N] {g h : SL(2,ℤ)}
    (den : cuspLevelDivisor N hn g=cuspLevelDivisor N hn h) : rationalBoundary hn g=rationalBoundary hn h := by
  suffices eq : rationalPrime hn g=rationalPrime hn h from Subtype.ext (congrArg (inversePoint ℚ N hn.ne') eq)
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro a
  change specialization hn g (rationalChartInclusion hn a)=0 ↔ specialization hn h (rationalChartInclusion hn a)=0
  rw [specialization_zero,specialization_zero,inclusion_value]
  by_cases z : a.val=0
  · rw [z,map_zero,map_zero,map_zero]
  obtain ⟨f,hf⟩ := (Degeneracy.fourierEquiv hn.ne').surjective a.val
  have fz : f≠0 := fun nf ↦ z (hf.symm.trans (nf ▸ map_zero _))
  let u : Functions N := Additive.ofMul (Units.mk0 f fz)
  have eq : FourierDivisor.function hn.ne' u.toMul.val = a.val := hf
  rw [← eq,rational_valuation_denominator hn u den]

theorem extend_residue (φ : RR →ₐ[ℚ] ℂ) :
    ∃ s : RC →ₐ[ℂ] ℂ, ∀ b : RR, s (rationalChartInclusion hn b)=φ b := by
  let c := reciprocalChartEquiv ℂ N hn.ne'
  let ψ : (ℂ ⊗[ℚ] RR) →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) φ (fun _ _ ↦ mul_comm ..)
  refine ⟨ψ.comp c.symm.toAlgHom,fun b ↦ ?_⟩
  change ψ (c.symm (c (1 ⊗ₜ[ℚ] b)))=_
  rw [c.symm_apply_apply]
  change (1:ℂ) * φ b = φ b
  exact one_mul _

theorem quotient_embedding {A : Type} [CommRing A] [Algebra ℚ A] (I : Ideal A) [I.IsMaximal]
    (pos : 0<Module.finrank ℚ (A ⧸ I)) : ∃ φ : A →ₐ[ℚ] ℂ, ∀ a, φ a=0 ↔ a∈I := by
  let _ := Ideal.Quotient.field I
  let _ : FiniteDimensional ℚ (A ⧸ I) := Module.finite_of_finrank_pos pos
  let j : (A ⧸ I) →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨j.comp (Ideal.Quotient.mkₐ ℚ I),fun a ↦ ?_⟩
  change j (Ideal.Quotient.mk I a)=0 ↔ _
  exact (j.injective.eq_iff' (map_zero j)).trans Ideal.Quotient.eq_zero_iff_mem

theorem rationalBoundary_surjective [NeZero N] : Surjective (rationalBoundary hn) := by
  rintro ⟨P,outside⟩
  obtain ⟨v,ev⟩ := exists_inversePoint ℚ N hn.ne' P outside
  have mem := (CompactWeil.boundary_iff ℚ N hn.ne' v).mp (ev.symm ▸ outside)
  let _ : IsDedekindDomain RR := CompactChart.dedekind true ℚ N hn.ne'
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ := BinaryProj.model_proper ℚ N hn.ne'
  have pos := residueDegree_positive ℚ (modelToConstants ℚ N hn.ne') (inversePoint ℚ N hn.ne' v)
  rw [inversePoint_degree] at pos
  obtain ⟨φ,ker⟩ := quotient_embedding v.asIdeal pos
  obtain ⟨s,ext⟩ := extend_residue hn φ
  have kernel (a : RR) : s (rationalChartInclusion hn a)=0 ↔ a∈v.asIdeal := by
    rw [ext]
    exact ker a
  have origin : s tC=0 := inverse_change hn ▸ (kernel tQ).mpr mem
  obtain ⟨g,eg⟩ := specialization_surjective hn s origin
  refine ⟨g,Subtype.ext ((congrArg (inversePoint ℚ N hn.ne') ?_).trans ev)⟩
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro a
  change specialization hn g (rationalChartInclusion hn a)=0 ↔ _
  rw [eg]
  exact kernel a

theorem denominator_representative [NeZero N] (g : SL(2,ℤ)) :
    rationalBoundary hn (denominatorCusp (cuspLevelDivisor N hn g).val)=rationalBoundary hn g := by
  let d := cuspLevelDivisor N hn g
  apply rationalBoundary_denominator hn
  apply Subtype.ext
  change N.gcd ((denominatorCusp d.val) 1 0).natAbs=d.val
  rw [show ((denominatorCusp d.val) 1 0).natAbs=d.val from Int.natAbs_natCast _]
  exact Nat.gcd_eq_right (Nat.dvd_of_mem_divisors d.property)

theorem denominators_surjective : Surjective (fun d : ↥N.divisors ↦ rationalBoundary hn (denominatorCusp d.val)) := by
  let _ : NeZero N := ⟨hn.ne'⟩
  intro p
  obtain ⟨g,rfl⟩ := rationalBoundary_surjective hn p
  exact ⟨cuspLevelDivisor N hn g,denominator_representative hn g⟩

theorem rationalBoundary_card_le : Nat.card BD ≤ N.divisors.card := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_surjective _ (denominators_surjective hn)

def denominatorEquiv : ↥N.divisors ≃ BD := by
  classical
  let _ := Fintype.ofFinite BD
  apply Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨denominators_surjective hn,?_⟩)
  have eq := Nat.le_antisymm (CompactHecke.boundary_card_ge_divisors hn) (rationalBoundary_card_le hn)
  simpa only [Fintype.card_coe,Nat.card_eq_fintype_card] using eq

theorem rationalBoundary_eq_iff [NeZero N] (g h : SL(2,ℤ)) :
    rationalBoundary hn g=rationalBoundary hn h ↔ cuspLevelDivisor N hn g=cuspLevelDivisor N hn h := by
  refine ⟨fun e ↦ (denominatorEquiv hn).injective ?_,rationalBoundary_denominator hn⟩
  exact ((denominator_representative hn g).trans e).trans (denominator_representative hn h).symm

end OggCES.J0.ComplexCusp
