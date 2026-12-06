import OggCES.DyadicJacobianReduction
import Theorems.Thm_ModularCurve_IgusaScheme_isProper_and_smooth_and_geometricallyIntegral
import Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected
import Theorems.Thm_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete
import Theorems.Thm_IsAdicComplete_of_isNilpotent
import Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected

/-! # Global functions and units on the good modular curve modulo four -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
local prefix:max "↧" => CommRingCat.of

namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP

set_option backward.isDefEq.respectTransparency.types false in
/-- Proper flat curves with geometrically integral fibres have only scalar
global functions after base change to a complete Noetherian local ring. -/
theorem global_sections_complete_local_of_model {R : Type} [CommRing R] {X : Scheme.{0}}
    (c : X ⟶ Spec ↧R) [IsProper c] [Flat c] [GeometricallyIntegral c]
    {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (i : R →+* B) :
    Function.Bijective (pullback.snd c (Spec.map (CommRingCat.ofHom i))).appTop := by
  let t := pullback.snd c (Spec.map (CommRingCat.ofHom i))
  have : IsProper t := inferInstanceAs (IsProper (pullback.snd _ _))
  have : GeometricallyIntegral t := inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  let sp := Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))
  let fibre := pullback.snd t sp
  have : IsProper fibre := inferInstanceAs (IsProper (pullback.snd t sp))
  have : GeometricallyIntegral fibre := inferInstanceAs (GeometricallyIntegral (pullback.snd t sp))
  have : GeometricallyConnected fibre := GeometricallyIrreducible.geometricallyConnected fibre
  apply bijective_appTop_of_isProper_of_flat_of_isAdicComplete t
  exact bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected
    (K := ResidueField B) fibre

set_option backward.isDefEq.respectTransparency.types false in
/-- All global functions on the good curve over a complete Noetherian local
base are scalars. -/
theorem global_sections_complete_local (N p : ℕ) [NeZero N] [Fact p.Prime] (hpN : ¬ p ∣ N)
    {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (i : baseRing p →+* B) :
    Function.Bijective (pullback.snd (igusaTo N p) (Spec.map (CommRingCat.ofHom i))).appTop := by
  obtain ⟨proper, smooth, integral⟩ := isProper_and_smooth_and_geometricallyIntegral N p hpN
  exact global_sections_complete_local_of_model (igusaTo N p) i

abbrev modFourIdeal : Ideal (baseRing 2) := Ideal.span {(4 : baseRing 2)}
abbrev modFourRing := baseRing 2 ⧸ modFourIdeal
abbrev modFourCurve (N : ℕ) [NeZero N] :=
  pullback (igusaTo N 2) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal)))
abbrev modFourCurveMap (N : ℕ) [NeZero N] :=
  pullback.snd (igusaTo N 2) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal)))

/-- The scalar map from the local integers onto the global functions of the
actual integral modular curve after reduction modulo four. -/
def modFourScalar (N : ℕ) [NeZero N] : baseRing 2 →+* Γ(modFourCurve N, ⊤) :=
  (((Scheme.ΓSpecIso ↧modFourRing).inv ≫ (modFourCurveMap N).appTop).hom).comp (Ideal.Quotient.mk modFourIdeal)

private theorem maximal_ideal_square_mod_four :
    let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
    (maximalIdeal (baseRing 2))^2 = modFourIdeal := by
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  change (maximalIdeal (baseRing 2))^2 = modFourIdeal
  rw [GaloisRep.ratLocalizedAt.maximalIdeal_eq_span_natCast 2 Nat.prime_two, Ideal.span_singleton_pow]
  norm_num [modFourIdeal]

private theorem quotient_nontrivial : Nontrivial modFourRing := by
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  apply Ideal.Quotient.nontrivial_iff.mpr
  apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (baseRing 2)).ne_top
  rw [← maximal_ideal_square_mod_four]
  exact Ideal.pow_le_self (by decide)

/-- Global functions modulo four on a proper flat model with geometrically
integral fibres over the dyadic local integers. -/
theorem modFour_global_sections_of_model {X : Scheme.{0}} (c : X ⟶ Spec ↧(baseRing 2))
    [IsProper c] [Flat c] [GeometricallyIntegral c] :
    Function.Bijective ((Scheme.ΓSpecIso ↧modFourRing).inv ≫ (pullback.snd c
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal)))).appTop).hom := by
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  have := quotient_nontrivial
  let q := Ideal.Quotient.mk modFourIdeal
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have nil : IsNilpotent (maximalIdeal modFourRing) := by
    refine ⟨2, ?_⟩
    rw [← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, ← Ideal.map_pow,
      maximal_ideal_square_mod_four]
    exact Ideal.map_quotient_self _
  have := IsAdicComplete.of_isNilpotent nil
  exact (global_sections_complete_local_of_model c q).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso ↧modFourRing).inv)

/-- On the first infinitesimal thickening of the special fibre all global
functions come from the base, uniquely modulo four. -/
theorem modFour_global_sections (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N) :
    Function.Bijective ((Scheme.ΓSpecIso ↧modFourRing).inv ≫ (modFourCurveMap N).appTop).hom := by
  obtain ⟨proper,smooth,integral⟩ := isProper_and_smooth_and_geometricallyIntegral N 2 hN
  exact modFour_global_sections_of_model (igusaTo N 2)

/-- Every global unit on the mod-four fibre of such a model lifts to a
unit in the dyadic local integers. -/
theorem modFour_global_unit_lifts_of_model {X : Scheme.{0}} (c : X ⟶ Spec ↧(baseRing 2))
    [IsProper c] [Flat c] [GeometricallyIntegral c] :
    let q := Ideal.Quotient.mk modFourIdeal
    let b := ((Scheme.ΓSpecIso ↧modFourRing).inv ≫ (pullback.snd c (Spec.map (CommRingCat.ofHom q))).appTop).hom
    Function.Surjective (Units.map (b.comp q).toMonoidHom) := by
  intro q b
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  have := quotient_nontrivial
  let e := RingEquiv.ofBijective _ (modFour_global_sections_of_model c)
  intro u
  let v := Units.map e.symm.toMonoidHom u
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (v : modFourRing)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk modFourIdeal) Ideal.Quotient.mk_surjective
  have au : IsUnit a := (isUnit_map_iff (Ideal.Quotient.mk modFourIdeal) a).mp (ha ▸ v.isUnit)
  refine ⟨au.unit, Units.ext ?_⟩
  change e (Ideal.Quotient.mk modFourIdeal (au.unit : baseRing 2)) = (u : _)
  rw [au.unit_spec, ha]
  exact e.apply_symm_apply _

/-- In particular the global unit comparing two square trivializations
modulo four lifts to a single unit of ℤ localized at two. -/
theorem modFour_global_unit_lifts (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N) :
    Function.Surjective (Units.map (modFourScalar N).toMonoidHom) := by
  obtain ⟨proper,smooth,integral⟩ := isProper_and_smooth_and_geometricallyIntegral N 2 hN
  exact modFour_global_unit_lifts_of_model (igusaTo N 2)

end ModularCurve.IgusaScheme
