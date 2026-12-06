import OggCES.GammaOneInvariantCharacter
import OggCES.DyadicCentralProductRestriction
import OggCES.DyadicFiniteCentralProduct
import OggCES.DyadicSecondCohomology
import Theorems.Thm_Ihara_hasTrivialSchurMultiplier_SL2_ZMod_prime_pow

/-! # Detection of cubic factor sets on the Borel at a tame level prime -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix DyadicCohomology
open OggCES.J1.PrincipalCharacter
open scoped MatrixGroups

private theorem primitive_of_schur {G A : Type} [Group G] [CommGroup A]
    (ω : FactorSet G A) (perfect : commutator G=⊤) (schur : Ihara.HasTrivialSchurMultiplier G) :
    ∃ t, ω.IsPrimitive t := by
  let π := ω.projection
  have onto : Function.Surjective π := fun g => ⟨⟨g,1⟩,rfl⟩
  let χ : π.ker →* A := {
    toFun := fun k => k.val.coeff
    map_one' := rfl
    map_mul' := by
      intro k l
      change k.val.coeff*l.val.coeff*ω.value k.val.base l.val.base = _
      rw [show k.val.base=1 from k.property,ω.one_left,mul_one] }
  have inv (d : ω.Extension) (k : π.ker) :
      χ ⟨d*k.val*d⁻¹,π.normal_ker.conj_mem _ k.property d⟩=χ k := by
    have hk : ω.scalar k.val.coeff=k.val := ω.scalar_of_base_one k.val k.property
    have com := ω.scalar_commute k.val.coeff d
    rw [hk] at com
    change (d*k.val*d⁻¹).coeff=k.val.coeff
    rw [← com.eq,mul_inv_cancel_right]
  obtain ⟨ψ,extend⟩ := extend_kernel_character π onto perfect schur χ inv
  exact ω.primitive_iff_retraction.mpr ⟨ψ,fun a => extend ⟨ω.scalar a,rfl⟩⟩

/-- At each prime r≥5 and every r-power modulus, restriction to the lower
Borel detects cubic factor sets in the projective congruence quotient,
including the primes r congruent to −1 modulo three. -/
theorem cubic_primitive_of_borel {r e : ℕ} [Fact r.Prime] (large : 5≤r) (he : 0<e)
    (M m : ℕ) {A : Type} [CommGroup A] (cube : ∀ a : A, a^3=1)
    (ω : FactorSet (projectiveProduct r e M m) A)
    (split : ∃ t, (ω.pull (borelProduct (r:=r) he M m).subtype).IsPrimitive t) :
    ∃ t, ω.IsPrimitive t := by
  obtain ⟨v,hv⟩ := split
  let ρ := projectivize r e M m
  have perfect := (Ihara.isPerfect_SL2_ZMod_prime_pow (Fact.out : r.Prime) large he.ne').commutator_eq_top
  have schur := Ihara.hasTrivialSchurMultiplier_SL2_ZMod_prime_pow (Fact.out : r.Prime) large he.ne'
  apply ω.central_product_primitive ρ (QuotientGroup.mk'_surjective _) _ (diagonalSign_square r e M m)
    ((QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)) (fun x hx => (QuotientGroup.eq_one_iff _).mp hx) _ (1 : levelImage M m →* A)
  · intro a two
    exact Or.inl ((pow_eq_one_iff_of_coprime (show Nat.Coprime 2 3 by decide)).mp ⟨two,cube a⟩)
  · exact primitive_of_schur _ perfect schur
  · let j := imageInBorel (r:=r) he M m
    refine ⟨fun x => v (j x),fun x y => ?_⟩
    change v (j x)*v (j y)=v (j (x*y))*ω.value (j x).val (j y).val
    rw [map_mul]
    exact hv (j x) (j y)
  · intro χ
    ext x
    exact χ.mem_ker.mp (Abelianization.commutator_subset_ker χ (perfect ▸ Subgroup.mem_top x))

/-- The restriction on mathlib's second group cohomology for cubic
coefficients with trivial action is injective at every tame prime r≥5. -/
theorem cubic_second_restriction_injective {r e : ℕ} [Fact r.Prime] (large : 5≤r) (he : 0<e)
    (M m : ℕ) (A : Type) [CommGroup A] (cube : ∀ a : A, a^3=1) :
    Function.Injective (secondRestriction (borelProduct (r:=r) he M m).subtype A) :=
  secondRestriction_injective_of_primitives _ (cubic_primitive_of_borel large he M m cube)

end OggCES.J0.CubicDescent

