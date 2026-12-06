import OggCES.DyadicAffineTwoFibre
import OggCES.DyadicModularTwist
import OggCES.DyadicRelativeClosure
import Definitions.Def_GaloisRep_RatLocalizedAtResidue

/-! # The actual characteristic-two fibre of the mod-four modular curve -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP OggCES.DyadicPicard OggCES.DyadicClosure
local notation "R" => baseRing 2
local prefix:max "↧" => CommRingCat.of

private theorem onto_residue : Function.Surjective (algebraMap R (ZMod 2)) := by
  intro a
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective a
  exact ⟨(n:R), (map_intCast _ n).trans hn⟩

private theorem residue_ker : RingHom.ker (algebraMap R (ZMod 2)) = Ideal.span {(2:R)} := by
  let _ := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (algebraMap R (ZMod 2)) onto_residue)).trans
    (GaloisRep.ratLocalizedAt.maximalIdeal_eq_span_natCast 2 Nat.prime_two)

/-- The structural quotient map from the actual mod-four local base to the prime field. -/
def modFourToPrime : modFourRing →+* ZMod 2 :=
  Ideal.Quotient.lift modFourIdeal (algebraMap R (ZMod 2)) (by
    intro x hx
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
    rw [ha, map_mul, map_ofNat, show (4:ZMod 2) = 0 by decide, zero_mul])

theorem modFourToPrime_surjective : Function.Surjective modFourToPrime := by
  intro a
  obtain ⟨x,hx⟩ := onto_residue a
  exact ⟨Ideal.Quotient.mk modFourIdeal x,hx⟩

theorem modFourToPrime_ker : RingHom.ker modFourToPrime = Ideal.span {(2:modFourRing)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr : r ∈ RingHom.ker (algebraMap R (ZMod 2)) := hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (residue_ker ▸ hr)
    apply Ideal.mem_span_singleton.mpr
    exact ⟨Ideal.Quotient.mk modFourIdeal b, by rw [hb, map_mul, map_ofNat]⟩
  · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change modFourToPrime 2 = 0
    rw [map_ofNat]
    decide

theorem four_eq_zero_modFourRing : (4:modFourRing) = 0 := by
  change Ideal.Quotient.mk modFourIdeal (4:R) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

abbrev primeCurve (N : ℕ) [NeZero N] := pullback (igusaTo N 2) (affineBase R (ZMod 2))
abbrev primeProjection (N : ℕ) [NeZero N] := pullback.fst (igusaTo N 2) (affineBase R (ZMod 2))
abbrev primeBase (N : ℕ) [NeZero N] := pullback.snd (igusaTo N 2) (affineBase R (ZMod 2))
private abbrev fourSpec := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal))
private abbrev twoSpec := Spec.map (CommRingCat.ofHom modFourToPrime)

private theorem base_triangle : twoSpec ≫ fourSpec = affineBase R (ZMod 2) := by
  rw [← Spec.map_comp]
  rfl

/-- The map from the original F₂-fibre to the first infinitesimal thickening. -/
def primeToFour (N : ℕ) [NeZero N] : primeCurve N ⟶ modFourCurve N :=
  pullback.lift (primeProjection N) (primeBase N ≫ twoSpec)
    (by rw [Category.assoc, base_triangle]; exact pullback.condition)

theorem primeToFour_projection (N : ℕ) [NeZero N] :
    primeToFour N ≫ modFourProjection N = primeProjection N := pullback.lift_fst _ _ _

theorem primeToFour_cartesian (N : ℕ) [NeZero N] :
    IsPullback (primeToFour N) (primeBase N) (modFourCurveMap N) twoSpec := by
  refine IsPullback.of_right (h₁₂ := modFourProjection N) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (igusaTo N 2) fourSpec)
  rw [primeToFour_projection, base_triangle]
  exact IsPullback.of_hasPullback _ _

instance (N : ℕ) [NeZero N] : IsClosedImmersion (primeToFour N) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (primeToFour_cartesian N).flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom modFourToPrime) modFourToPrime_surjective)

/-- These are the actual sections of the two modular fibres. The reduction
map lifts units and the square of a lift is independent of the lift. -/
theorem primeToFour_affine_sections (N : ℕ) [NeZero N] {U : (modFourCurve N).Opens}
    (affine : IsAffineOpen U) :
    let φ := ((primeToFour N).app U).hom
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(2:Γ(modFourCurve N,U))} ∧
      Function.Surjective (Units.map φ.toMonoidHom) ∧ ∀ a b : Γ(modFourCurve N,U), φ a = φ b → a^2 = b^2 :=
  affine_sections_of_mod_two_pullback four_eq_zero_modFourRing modFourToPrime modFourToPrime_surjective
    modFourToPrime_ker (modFourCurveMap N) (primeBase N) (primeToFour N) (primeToFour_cartesian N) affine

end ModularCurve.IgusaScheme
