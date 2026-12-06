import OggCES.DyadicFiniteCentralProduct
import OggCES.DyadicCentralProductRestriction
import OggCES.DyadicLocalCharacters
import OggCES.DyadicLocalSchur
import OggCES.DyadicSecondCohomology
import OggCES.DyadicQuarticDirichlet

/-! # Lemma C at the actual finite congruence factors

Restriction H²(Q, μ₂∞) → H²(Q', μ₂∞) is injective. The modulus of the
second factor is divisible by four, so the sign required for the
central quotient is provided by the quartic eta character. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CubicCharacter DyadicCharacter
open scoped MatrixGroups

theorem image_quartic_eta_character (M m : ℕ) (four : 4∣m) :
    ∃ ψ : levelImage M m →* Mu, ψ (imageSign M m)=muSign ∧
      ∀ g : Gamma0 M, (ψ ((reduceOn M m).rangeRestrict g)).val=etaSixCharacter g.val := by
  let χ : Gamma0 M →* Mu := (etaSixCharacter.comp (Gamma0 M).subtype).codRestrict _ fun g ↦
    ⟨2,etaSixCharacter_four g.val⟩
  let f := (reduceOn M m).rangeRestrict
  have kernel : f.ker ≤ χ.ker := by
    intro g hg
    apply Subtype.ext
    apply Units.ext
    have mem : g.val∈Gamma m := Gamma_mem'.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))
    have eqn := quartic_principal (TraceCongruence.gamma_anti four mem)
    change Complex.I^(quarticExponent g.val).val=1
    simp [eqn]
  let onto := (reduceOn M m).rangeRestrict_surjective
  let ψ := f.liftOfRightInverse _ (Function.surjInv_eq onto) ⟨χ,kernel⟩
  have comp : ψ.comp f=χ := f.liftOfRightInverse_comp _ (Function.surjInv_eq onto) ⟨χ,kernel⟩
  have e := DFunLike.congr_fun comp (negativeId M)
  exact ⟨ψ,e.trans (Subtype.ext etaSixCharacter_negative),fun g ↦ congrArg Subtype.val (DFunLike.congr_fun comp g)⟩

theorem image_character_at_sign (M m : ℕ) (four : 4∣m) :
    ∃ ψ : levelImage M m →* Mu, ψ (imageSign M m)=muSign := by
  obtain ⟨ψ,sg,_⟩ := image_quartic_eta_character M m four
  exact ⟨ψ,sg⟩

theorem primitive_of_borel_restriction {r e : ℕ} [Fact r.Prime] (odd : Odd r) (he : 0<e)
    (M m : ℕ) (four : 4∣m) (ω : FactorSet (projectiveProduct r e M m) Mu)
    (restricted : ∃ t, (ω.pull (borelProduct (r:=r) he M m).subtype).IsPrimitive t) :
    ∃ t, ω.IsPrimitive t := by
  obtain ⟨ψ,atSign⟩ := image_character_at_sign M m four
  obtain ⟨v,hv⟩ := restricted
  let ρ := projectivize r e M m
  let z := diagonalSign r e M m
  apply ω.central_product_primitive ρ (QuotientGroup.mk'_surjective _) z (diagonalSign_square ..)
    ((QuotientGroup.eq_one_iff _).mpr (Or.inr rfl))
    (fun x hx ↦ (QuotientGroup.eq_one_iff x).mp hx)
    (sl_no_two_character he odd mu_is_two_group) ψ
  · intro a sq
    exact (mu_square_one a sq).imp_right (fun h ↦ h.trans atSign.symm)
  · exact local_factor_set_is_primitive odd he _
  · let i := imageInBorel (r:=r) he M m
    refine ⟨fun x ↦ v (i x),fun x y ↦ ?_⟩
    change v (i x)*v (i y)=v (i (x*y))*ω.value (i x).val (i y).val
    rw [map_mul]
    exact hv (i x) (i y)

/-- The restriction in Manuscript Lemma C, in mathlib's H² of the trivial
integral representation on the two-primary complex roots of unity. -/
theorem lemmaC_restriction_injective {r e : ℕ} [Fact r.Prime] (odd : Odd r) (he : 0<e)
    (M m : ℕ) (four : 4∣m) :
    Function.Injective (secondRestriction (borelProduct (r:=r) he M m).subtype Mu) :=
  secondRestriction_injective_of_primitives _ (primitive_of_borel_restriction odd he M m four)

/-- The local H² group occurring in part (1) of Lemma C vanishes for all odd prime powers. -/
theorem local_second_cohomology_trivial {r e : ℕ} [Fact r.Prime] (odd : Odd r) (he : 0<e) :
    Subsingleton (groupCohomology.H2 (trivialCoefficients SL(2,ZMod (r^e)) Mu)) :=
  secondCohomology_subsingleton_of_primitives (local_factor_set_is_primitive odd he)

end OggCES.J0.DyadicCohomology

