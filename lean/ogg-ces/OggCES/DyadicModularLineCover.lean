import OggCES.DyadicModularSquareLift
import OggCES.DyadicModularTwoFibre
import OggCES.DyadicFrameSquareDescent
import OggCES.DyadicModularDivisorModel

/-! # The étale normalization attached to an integral square-trivial modular line -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicCurve.SemistableModel OggCES.DyadicCover OggCES.DyadicPicard
open scoped MonoidalCategory

namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP
local prefix:max "↧" => CommRingCat.of
variable (N : ℕ) [NeZero N]
local notation "Xint" => ModularCurve.IgusaScheme N 2
local notation "P" => modFourProjection N
local notation "G" => primeToFour N

local instance : IsIntegral Xint := isIntegral N 2

set_option backward.isDefEq.respectTransparency.types false in
instance modFourProjection_isClosedImmersion : IsClosedImmersion P := by
  change IsClosedImmersion (pullback.fst (igusaTo N 2)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal))))
  exact MorphismProperty.pullback_fst _ _ (IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal)) Ideal.Quotient.mk_surjective)

set_option backward.isDefEq.respectTransparency.types false in
/-- A square cover on the integral curve, with the line, local coefficients,
meromorphic square class and a single base twist all recorded together. -/
structure LineKummerCover (L : (Xint).Modules) where
  cover : (Xint).OrderedAffineCover
  frames : SquareFrames (G ≫ P) cover L
  radicand : (Xint).functionFieldˣ
  scalar : (baseRing 2)ˣ
  meromorphic : ∀ (i : cover.ι) (η : genericPoint Xint ∈ cover.U i),
    ∃ h : (Xint).functionFieldˣ, radicand = h^2 * genericUnit η (frames.coefficient i)
  modFour : ∀ i, ∃ b : (Γ(modFourCurve N, P ⁻¹ᵁ cover.U i))ˣ,
    ((P).app (cover.U i)).hom (frames.coefficient i).val =
      restrictSection (X := modFourCurve N) (le_top : P ⁻¹ᵁ cover.U i ≤ ⊤)
        (modFourScalar N scalar.val) * b.val^2
  normalization :
    let a := baseToFunctionField (igusaTo N 2) (scalar⁻¹).val * radicand.val
    IsFinite (genericMap a).fromNormalization ∧ Etale (genericMap a).fromNormalization

set_option backward.isDefEq.respectTransparency.types false in
/-- On an affine cover of the good integral modular curve, the actual
reduction from level four to level two has the required unit lifts on
each chart and kernel bound on every ordered intersection. -/
theorem modFour_affine_cover_reduction (odd : ¬ 2 ∣ N) (V : (Xint).OrderedAffineCover) :
    (∀ U : (modFourCurve N).Opens, (4:Γ(modFourCurve N,U)) = 0) ∧
    (∀ i, Function.Surjective (pullUnits G (P ⁻¹ᵁ V.U i))) ∧
    (∀ s : V.Idx 1, RingHom.ker ((G).app (P ⁻¹ᵁ V.inter s)).hom ≤
      Ideal.span {(2:Γ(modFourCurve N,P ⁻¹ᵁ V.inter s))}) := by
  have proper : IsProper (igusaTo N 2) := (isProper_and_smooth_and_geometricallyIntegral N 2 odd).1
  have four (U : (modFourCurve N).Opens) : (4 : Γ(modFourCurve N,U)) = 0 := by
    let q := ((Scheme.ΓSpecIso ↧modFourRing).inv ≫ (modFourCurveMap N).appLE ⊤ U le_top).hom
    simpa only [map_ofNat, map_zero] using congrArg q four_eq_zero_modFourRing
  have onto (i : V.ι) := (primeToFour_affine_sections N ((V.isAffineOpen i).preimage P)).2.2.1
  have ker (s : V.Idx 1) := (primeToFour_affine_sections N
    ((Scheme.OrderedAffineCover.isAffineOpen_inter (igusaTo N 2) V s).preimage P)).2.1.le
  exact ⟨four,onto,ker⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A global mod-four comparison unit yields the same scalar in the
localized rational integers on all charts. -/
theorem exists_scalar_of_mod_four_unit (odd : ¬ 2 ∣ N) (V : (Xint).OrderedAffineCover)
    (a : ∀ i, (Γ(Xint,V.U i))ˣ) (d : (Γ(modFourCurve N,⊤))ˣ)
    (hd : ∀ i, ∃ b : (Γ(modFourCurve N,P ⁻¹ᵁ V.U i))ˣ,
      pullUnits P (V.U i) (a i) = resUnits le_top d * b^2) :
    ∃ c : (baseRing 2)ˣ, ∀ i, ∃ b : (Γ(modFourCurve N,P ⁻¹ᵁ V.U i))ˣ,
      ((P).app (V.U i)).hom (a i).val = restrictSection (X := modFourCurve N)
        (le_top : P ⁻¹ᵁ V.U i ≤ ⊤) (modFourScalar N c.val) * b.val^2 := by
  obtain ⟨c,hc⟩ := modFour_global_unit_lifts N odd d
  have lift (i : V.ι) : ∃ b : (Γ(modFourCurve N, P ⁻¹ᵁ V.U i))ˣ,
      ((P).app (V.U i)).hom (a i).val =
        restrictSection (X := modFourCurve N) (le_top : P ⁻¹ᵁ V.U i ≤ ⊤)
          (modFourScalar N c.val) * b.val^2 := by
    obtain ⟨b,hb⟩ := hd i
    rw [← hc] at hb
    exact ⟨b,congrArg Units.val hb⟩
  exact ⟨c,lift⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- On the good integral modular curve every invertible line with trivial
square and trivial special fibre has a finite étale Kummer normalization. -/
theorem exists_lineKummerCover (odd : ¬ 2 ∣ N) (L : (Xint).Modules)
    (line : Scheme.Modules.IsInvertible L) (square : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _)) :
    Nonempty (LineKummerCover N L) := by
  have proper : IsProper (igusaTo N 2) := (isProper_and_smooth_and_geometricallyIntegral N 2 odd).1
  have : CompactSpace Xint := QuasiCompact.compactSpace_of_compactSpace (igusaTo N 2)
  have sp : Nonempty ((Scheme.Modules.pullback (G ≫ P)).obj L ≅ 𝟙_ _) :=
    ⟨(Scheme.Modules.pullbackCongr (primeToFour_projection N)).app L ≪≫ special.some⟩
  obtain ⟨V,⟨data⟩⟩ := exists_square_frames (G ≫ P) L line square sp
  obtain ⟨g,hg⟩ := data.exists_meromorphic
  obtain ⟨four,onto,ker⟩ := modFour_affine_cover_reduction N odd V
  obtain ⟨d,hd⟩ := data.exists_mod_four_unit P G four onto ker
  obtain ⟨c,lift⟩ := exists_scalar_of_mod_four_unit N odd V data.coefficient d hd
  exact ⟨⟨V,data,g,c,hg,lift,finite_etale_of_mod_four_square_lifts N V data.coefficient g hg c lift⟩⟩

end ModularCurve.IgusaScheme

namespace ModularCurve
open AlgebraicCurve IsLocalRing JZeroNeronObjectAtP AlgebraicGeometry.RelPicard Polynomial
local notation "Qbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N]
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- A nonzero rational point in the dyadic reduction kernel supplies this
étale normalization from the very line representing its geometric divisor. -/
theorem jZero_exists_dyadic_lineKummerCover (odd : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2] (z : JZero N) (hz : z ≠ 0)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := ↥Fbar), Pic0.mk D = z ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
      ∃ κ : F₀, κ ≠ 0 ∧ (∀ v : Place Qbar Fbar, v.ord (ι κ) = 2 * D.val v) ∧
        (∀ a : Qbarˣ, Irreducible (Polynomial.X^2 - C (algebraMap Qbar Fbar a.val * ι κ))) ∧
        ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧ ∃ L : (IgusaScheme N 2).Modules,
          Nonempty ((Scheme.Modules.pullback (pullback.fst (IgusaScheme.igusaTo N 2) (genPt 2))).obj L
            ≅ M.geometricDivisorLine D.val) ∧
          ¬ Nonempty (M.geometricDivisorLine D.val ≅ 𝟙_ _) ∧ Nonempty (IgusaScheme.LineKummerCover N L) := by
  obtain ⟨D,hD,inv,κ,nz,ords,irr,M,hJ,L,line,square,sp,geom,nt⟩ :=
    jZero_exists_dyadic_radicand_and_model_line N odd A hA z hz fixed torsion red
  exact ⟨D,hD,inv,κ,nz,ords,irr,M,hJ,L,geom,nt,IgusaScheme.exists_lineKummerCover N odd L line square sp⟩

end ModularCurve
