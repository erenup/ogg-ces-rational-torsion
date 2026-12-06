import OggCES.CubicTwoPowerSchur
import OggCES.DyadicCongruenceProjection

/-! # Borel restriction for cubic coefficients at all primes away from three -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix DyadicCohomology
open scoped MatrixGroups

/-- Borel restriction detects cubic factor sets at every prime r≠3 for
a coefficient group of order at most three. At r=2 the prime-power
abelianization and the bound on stem kernels replace perfectness. -/
theorem prime_to_three_primitive_of_borel {r e : ℕ} [pr : Fact r.Prime] (away : r≠3) (he : 0<e)
    (M m : ℕ) {A : Type} [CommGroup A] [Finite A] (small : Nat.card A≤3) (cube : ∀ a : A, a^3=1)
    (ω : FactorSet (projectiveProduct r e M m) A)
    (split : ∃ t, (ω.pull (borelProduct (r:=r) he M m).subtype).IsPrimitive t) :
    ∃ t, ω.IsPrimitive t := by
  by_cases two : r=2
  · subst r
    obtain ⟨v,hv⟩ := split
    let ρ := projectivize 2 e M m
    have rigid (χ : SL(2,ZMod (2^e)) →* A) : χ=1 := by
      ext x
      exact (pow_eq_one_iff_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right e)).mp
        ⟨cube _,local_abelian_exponent he χ x⟩
    apply ω.central_product_primitive ρ (QuotientGroup.mk'_surjective _) _ (diagonalSign_square 2 e M m)
      ((QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)) (fun x hx => (QuotientGroup.eq_one_iff _).mp hx) rigid (1 : levelImage M m →* A)
    · intro a sq
      exact Or.inl ((pow_eq_one_iff_of_coprime (show Nat.Coprime 2 3 by decide)).mp ⟨sq,cube a⟩)
    · exact two_power_cubic_primitive he small cube _
    · let j := imageInBorel (r:=2) he M m
      refine ⟨fun x => v (j x),fun x y => ?_⟩
      change v (j x)*v (j y)=v (j (x*y))*ω.value (j x).val (j y).val
      rw [map_mul]
      exact hv (j x) (j y)
  · have bound := pr.out.two_le
    obtain ⟨k,hk⟩ := pr.out.odd_of_ne_two two
    have large : 5≤r := by omega
    exact cubic_primitive_of_borel large he M m cube ω split

/-- The restriction map on the actual second cohomology has trivial kernel
for the cubic roots of unity over any field and every r≠3. -/
theorem prime_to_three_second_restriction_injective {r e : ℕ} [Fact r.Prime] (away : r≠3) (he : 0<e)
    (M m : ℕ) (L : Type) [Field L] :
    Function.Injective (secondRestriction (borelProduct (r:=r) he M m).subtype (rootsOfUnity 3 L)) :=
  secondRestriction_injective_of_primitives _ (prime_to_three_primitive_of_borel away he M m
    (card_rootsOfUnity L 3) (fun a : rootsOfUnity 3 L => Subtype.ext a.property))

end OggCES.J0.CubicDescent

