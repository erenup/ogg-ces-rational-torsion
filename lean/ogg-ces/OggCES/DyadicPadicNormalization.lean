import OggCES.CompletedModularCurve
import OggCES.DyadicDivisorNormalization

/-! # Normalization of the completed modular curve for a rational dyadic radicand -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve IsLocalRing
open OggCES.DyadicCover OggCES.GenericFibre
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP
variable (N : ℕ) [NeZero N]
local notation "Xint" => ModularCurve.IgusaScheme N 2
local instance : IsIntegral Xint := isIntegral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- On the curve over the actual 2-adic integers the normalization in
the pulled-back quadratic algebra is finite étale. The statement uses
the function field of the completed total space. -/
theorem finite_etale_padic_normalization_of_square_charts (odd : ¬ 2 ∣ N)
    {g : (Xint).functionField} (charts : HasLocalSquareCharts g) :
    let _ := (padicModel_good_reduction N 2 odd).2.2.2.1
    let j := (rationalPullback (padicProjection N 2) (padicProjection_genericPoint N 2 odd)).hom
    IsFinite (genericMap (j g)).fromNormalization ∧ Etale (genericMap (j g)).fromNormalization := by
  intro integral j
  have affine : IsAffineHom (padicProjection N 2) := by
    have p : IsAffineHom (padicBaseMap 2) := isAffineHom_of_isAffine _
    exact MorphismProperty.pullback_fst (P := @IsAffineHom) (igusaTo N 2) (padicBaseMap 2) p
  have : CharZero (Xint).functionField := functionField_charZero N 2
  have : CharZero (padicModel N 2).functionField := charZero_of_injective_ringHom (f := j) j.injective
  exact (charts.rationalPullback (padicProjection N 2) (padicProjection_genericPoint N 2 odd)).finite_etale
    (padicModel_good_reduction N 2 odd).2.2.2.2

end ModularCurve.IgusaScheme

namespace ModularCurve
open IgusaScheme JZeroNeronObjectAtP
variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀
local notation "Xint" => ModularCurve.IgusaScheme N 2
local instance : IsIntegral Xint := isIntegral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- For any rational κ with div κ = 2D on the geometric fibre, if [D]
is a nonzero rational torsion point reducing to zero, the same rational
scalar gives finite étale normalization both over ℤ₍₂₎ and over ℤ₂. -/
theorem jZero_padic_normalization_of_dyadic_radicand (odd : ¬ 2 ∣ N)
    (A : ValuationSubring Qbar) (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (nz : Pic0.mk D ≠ 0) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • Pic0.mk D = Pic0.mk D)
    (torsion : IsOfFinAddOrder (Pic0.mk D)) (red : reductionModL A N (Pic0.mk D) = 0)
    (κ : F₀ˣ) (ordκ : ∀ w : Place Qbar Fbar, w.ord (ι κ.val) = 2 * D.val w) :
    let _ := (padicModel_good_reduction N 2 odd).2.2.2.1
    ∃ (M : LevelModel N 2 A) (φ : ↥F₀ ≃+* (Xint).functionField) (a : ℚˣ),
      M.toLevelData.IsJacobian ∧
      (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
      (∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
        M.geometricFibreModel.ffEquiv (ι u)) ∧
      let g := φ (algebraMap ℚ F₀ a.val * κ.val)
      let j := (rationalPullback (padicProjection N 2) (padicProjection_genericPoint N 2 odd)).hom
      (IsFinite (genericMap g).fromNormalization ∧ Etale (genericMap g).fromNormalization) ∧
      (IsFinite (genericMap (j g)).fromNormalization ∧ Etale (genericMap (j g)).fromNormalization) := by
  intro integral
  obtain ⟨M,hJ,φ,base,field,a,charts⟩ := jZero_square_charts_of_dyadic_radicand N odd A hA D nz fixed torsion red κ ordκ
  exact ⟨M,φ,a,hJ,base,field,finite_etale_of_local_square_charts N charts,
    finite_etale_padic_normalization_of_square_charts N odd charts⟩

end ModularCurve

