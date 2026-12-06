import OggCES.ModularLineCoverOrders
import OggCES.RationalHalfDivisor
import OggCES.DyadicNormalizationIso

/-! # Comparing the dyadic line cover to a prescribed rational radicand -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve OggCES.DyadicCover
namespace ModularCurve.JZeroNeronObjectAtP
open IgusaScheme
variable {N : ℕ} [NeZero N] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "Qbar" => AlgebraicClosure ℚ
local notation "ι" => rationalFunctionHom F₀
local notation "Xint" => ModularCurve.IgusaScheme N 2
local instance : IsIntegral Xint := IgusaScheme.isIntegral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- Removing the integral scalar and the rational meromorphic square leaves
an explicit rational scalar twist of the prescribed radicand. -/
theorem rational_scalar_twist_square_factor
    (φ : ↥F₀ ≃+* (Xint).functionField) (c : (baseRing 2)ˣ) (k κ : F₀ˣ)
    (a : ℚˣ) (h : F₀ˣ) (ratio : k.val = algebraMap ℚ F₀ a.val * (κ.val*h.val^2)) :
    ∃ b : ℚˣ, φ (algebraMap (baseRing 2) F₀ (c⁻¹).val * k.val) =
      (φ h.val)^2 * φ (algebraMap ℚ F₀ b.val * κ.val) := by
  let d := Units.map (algebraMap (baseRing 2) ℚ).toMonoidHom (c⁻¹)
  refine ⟨d*a,?_⟩
  let x := φ (algebraMap (baseRing 2) F₀ (c⁻¹).val * k.val)
  let y := φ (algebraMap ℚ F₀ (d*a).val * κ.val)
  let t := Units.map φ.toMonoidHom h
  have eqn : x = t.val^2 * y := by
    change φ (algebraMap (baseRing 2) F₀ (c⁻¹).val * k.val) =
      (φ h.val)^2 * φ (algebraMap ℚ F₀ (d*a).val * κ.val)
    rw [← map_pow,← map_mul]
    apply congrArg φ
    rw [ratio, Units.val_mul, map_mul]
    have scalar : algebraMap ℚ F₀ d.val = algebraMap (baseRing 2) F₀ (c⁻¹).val :=
      (IsScalarTower.algebraMap_apply (baseRing 2) ℚ F₀ _).symm
    rw [scalar]
    ring
  exact eqn

set_option backward.isDefEq.respectTransparency.types false in
/-- Replace a finite étale Kummer normalization by a prescribed rational
radicand differing by a rational scalar and a meromorphic square. -/
theorem etale_rational_twist_of_square_factor
    (φ : ↥F₀ ≃+* (Xint).functionField) (c : (baseRing 2)ˣ) (k κ : F₀ˣ)
    (a : ℚˣ) (h : F₀ˣ) (ratio : k.val = algebraMap ℚ F₀ a.val * (κ.val*h.val^2))
    (norm :
      let x := φ (algebraMap (baseRing 2) F₀ (c⁻¹).val * k.val)
      IsFinite (genericMap x).fromNormalization ∧ Etale (genericMap x).fromNormalization) :
    ∃ b : ℚˣ, let y := φ (algebraMap ℚ F₀ b.val * κ.val)
              IsFinite (genericMap y).fromNormalization ∧ Etale (genericMap y).fromNormalization := by
  obtain ⟨b,factor⟩ := rational_scalar_twist_square_factor φ c k κ a h ratio
  exact ⟨b,(finite_etale_iff_of_square_factor _ _ (Units.map φ.toMonoidHom h) factor).mp norm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual cover furnishes an invariant geometric half-divisor E. If a
prescribed rational radicand has invariant half-divisor D of the same
class, a rational scalar twist of that radicand has finite étale
normalization on the entire localized integral model. -/
theorem LevelModel.exists_half_divisor_and_etale_twist_of_same_class
    (M : LevelModel N 2 A) {L : (Xint).Modules} (cover : LineKummerCover N L) :
    ∃ (φ : ↥F₀ ≃+* (Xint).functionField) (k : F₀ˣ)
      (E : Divisor.degZero (K := Qbar) (F := ↥Fbar)),
      φ k.val = cover.radicand.val ∧
      (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • E.val = E.val) ∧
      (∀ v : Place Qbar Fbar, v.ord (ι k.val) = 2 * E.val v) ∧ 2 • Pic0.mk E = 0 ∧
      ∀ D : Divisor.degZero (K := Qbar) (F := ↥Fbar),
        (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val) →
        ∀ κ : F₀ˣ, (∀ v : Place Qbar Fbar, v.ord (ι κ.val) = 2 * D.val v) →
        Pic0.mk E = Pic0.mk D → ∃ a : ℚˣ,
          let b := φ (algebraMap ℚ F₀ a.val * κ.val)
          IsFinite (genericMap b).fromNormalization ∧ Etale (genericMap b).fromNormalization := by
  obtain ⟨φ,k,hk,hbase,even,norm⟩ := M.exists_fourier_radicand_even_orders cover
  obtain ⟨E,inv,ordE,killed⟩ := exists_fixed_half_divisor_of_even_orders N k even
  refine ⟨φ,k,E,hk,hbase,inv,ordE,killed,?_⟩
  intro D fixed κ orders same
  obtain ⟨a,h,_,ratio⟩ := rational_twist_of_equivalent_geometric_divisors N E D inv fixed same 2 k κ ordE orders
  exact etale_rational_twist_of_square_factor φ cover.scalar k κ a h ratio norm

end ModularCurve.JZeroNeronObjectAtP

namespace ModularCurve
open IsLocalRing JZeroNeronObjectAtP Polynomial
variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀
local notation "Xint" => ModularCurve.IgusaScheme N 2
local instance : IsIntegral Xint := IgusaScheme.isIntegral N 2

/-- For an actual nonzero rational point in the reduction kernel, there is
a rational radicand for an étale normalization with invariant half-divisor
E. Identifying [E] with the original point suffices for the prescribed κ. -/
theorem jZero_dyadic_etale_twist_of_half_class_eq (odd : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2] (z : JZero N) (hz : z ≠ 0)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • z = z) (torsion : IsOfFinAddOrder z)
    (red : reductionModL A N z = 0) :
    ∃ (D E : Divisor.degZero (K := Qbar) (F := ↥Fbar)) (κ k : F₀ˣ) (φ : ↥F₀ ≃+* (Xint).functionField),
      Pic0.mk D = z ∧ (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val ∧
        arithmeticGalois F₀ σ • E.val = E.val) ∧
      (∀ v : Place Qbar Fbar, v.ord (ι κ.val) = 2 * D.val v ∧ v.ord (ι k.val) = 2 * E.val v) ∧
      (∀ c : Qbarˣ, Irreducible (Polynomial.X^2 - C (algebraMap Qbar Fbar c.val * ι κ.val))) ∧
      2 • Pic0.mk E = 0 ∧
      (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (IgusaScheme.igusaTo N 2) r) ∧
      let good := fun f : F₀ˣ ↦ ∃ a : ℚˣ,
        let b := φ (algebraMap ℚ F₀ a.val * f.val)
        IsFinite (genericMap b).fromNormalization ∧ Etale (genericMap b).fromNormalization
      good k ∧ (Pic0.mk E = z → good κ) := by
  obtain ⟨D,hD,inv,κ,nz,ords,irr,M,_,L,_,_,⟨cover⟩⟩ :=
    jZero_exists_dyadic_lineKummerCover N odd A hA z hz fixed torsion red
  obtain ⟨φ,k,E,_,baseE,fixedE,ordE,kill,test⟩ := M.exists_half_divisor_and_etale_twist_of_same_class cover
  let κ' := Units.mk0 κ nz
  exact ⟨D,E,κ',k,φ,hD,fun σ ↦ ⟨inv σ,fixedE σ⟩,fun v ↦ ⟨ords v,ordE v⟩,irr,kill,baseE,
    test E fixedE k ordE rfl, fun he ↦ test D inv κ' ords (he.trans hD.symm)⟩

end ModularCurve
