import OggCES.FrameOrderComparison
import OggCES.ModularFibreFourier
import OggCES.ModularDivisorCoordinates
import OggCES.ModularSectionNormalization
import OggCES.DyadicPrescribedCover

/-! # Étale normalization for the prescribed rational dyadic radicand -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve IsLocalRing
open OggCES.DyadicCover OggCES.DyadicPicard OggCES.GenericFibre
open scoped MonoidalCategory
namespace ModularCurve
open IgusaScheme JZeroNeronObjectAtP
variable {N : ℕ} [NeZero N] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀
local notation "Xint" => ModularCurve.IgusaScheme N 2
local instance : IsIntegral Xint := IgusaScheme.isIntegral N 2

omit [NeZero N] in
/-- The orders of the origin frame exhibit the difference between the
half-divisor of the radicand and the divisor of its line as principal. -/
theorem half_class_eq_of_frame_orders
    (D E : Divisor.degZero (K := Qbar) (F := ↥Fbar)) (d : Divisor Qbar Fbar)
    (hD : (QuotientAddGroup.mk d : Pic Qbar Fbar) = QuotientAddGroup.mk D.val)
    (k : F₀ˣ) (a : Fbarˣ)
    (half : ∀ w : Place Qbar Fbar, w.ord (ι k.val) = 2 * E.val w)
    (frames : ∀ w : Place Qbar Fbar, w.ord (ι k.val) = 2 * (d w + w.ord a.val)) :
    Pic0.mk E = Pic0.mk D := by
  have principal : Divisor.IsPrincipal (E.val - d) := by
    refine ⟨a.val,a.ne_zero,fun w ↦ ?_⟩
    change E.val w - d w = w.ord a.val
    have h := half w
    have g := frames w
    omega
  have h : (QuotientAddGroup.mk E.val : Pic Qbar Fbar) = QuotientAddGroup.mk d :=
    QuotientAddGroup.eq_iff_sub_mem.mpr principal
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change E.val - D.val ∈ Divisor.principal (K := Qbar) (F := ↥Fbar)
  exact QuotientAddGroup.eq_iff_sub_mem.mp (h.trans hD)

set_option backward.isDefEq.respectTransparency.types false in
/-- Identify the prescribed half-divisor class and retain local square
charts for one rational scalar twist of the prescribed function. -/
theorem JZeroNeronObjectAtP.LevelModel.exists_square_charts_of_geometric_divisor_line
    (M : LevelModel N 2 A) (odd : ¬ 2 ∣ N) (L : (Xint).Modules)
    (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _))
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (geom : Nonempty ((Scheme.Modules.pullback M.geometricFibreProjection).obj L ≅ M.geometricDivisorLine D.val))
    (κ : F₀ˣ) (ordκ : ∀ w : Place Qbar Fbar, w.ord (ι κ.val) = 2 * D.val w) :
    ∃ φ : ↥F₀ ≃+* (Xint).functionField,
      (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
      (∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
        M.geometricFibreModel.ffEquiv (ι u)) ∧
      ∃ a : ℚˣ, let y := φ (algebraMap ℚ F₀ a.val * κ.val)
                HasLocalSquareCharts y := by
  obtain ⟨d,c,cover⟩ := exists_sectionRadicand_with_charts N odd L line pairing special
  let m := M.geometricFibreProjection
  obtain ⟨C,hC⟩ := M.exists_frameCoordinates_of_divisorLine_iso ((Scheme.Modules.pullback m).obj L)
    (line.pullback m) D.val geom
  obtain ⟨φ,base,field⟩ := M.exists_fourier_equiv_geometricFibre
  let k : F₀ˣ := Units.map φ.symm.toMonoidHom d.radicand
  have hk : φ k.val = d.radicand.val := φ.apply_symm_apply _
  obtain ⟨a,orders⟩ := d.orders_from_line_coordinates M.geometricFibreModel m M.geometricFibreProjection_genericPoint C
  have ords (w : Place Qbar Fbar) : w.ord (ι k.val) = 2 * (C.divisor w + w.ord a.val) := by
    have e := orders w
    change w.ord (M.geometricFibreModel.ffEquiv.symm
      ((rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom d.radicand.val)) = _ at e
    rw [← hk,field,RingEquiv.symm_apply_apply] at e
    exact e
  obtain ⟨E,fixedE,half,_⟩ := exists_fixed_half_divisor_of_even_orders N k (fun w ↦ ⟨_,ords w⟩)
  have same := half_class_eq_of_frame_orders D E C.divisor hC k a half ords
  obtain ⟨D',fixedD',halfD',_⟩ := exists_fixed_half_divisor_of_even_orders N κ (fun w ↦ ⟨_,ordκ w⟩)
  have eqD : D'.val = D.val := by
    ext w
    have h := halfD' w
    have g := ordκ w
    omega
  obtain ⟨b,h,_,ratio⟩ := rational_twist_of_equivalent_geometric_divisors N E D fixedE (eqD ▸ fixedD') same 2 k κ half ordκ
  obtain ⟨b',factor⟩ := rational_scalar_twist_square_factor φ c k κ b h ratio
  rw [map_mul,base,hk] at factor
  exact ⟨φ,base,field,b',cover.of_square_factor (Units.map φ.toMonoidHom h) factor⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- For a square-trivial integral line which is trivial modulo two and
represents D on the geometric fibre, every rational function of divisor
2D has a rational scalar twist giving finite étale normalization. -/
theorem JZeroNeronObjectAtP.LevelModel.exists_etale_twist_of_geometric_divisor_line
    (M : LevelModel N 2 A) (odd : ¬ 2 ∣ N) (L : (Xint).Modules)
    (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _))
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (geom : Nonempty ((Scheme.Modules.pullback M.geometricFibreProjection).obj L ≅ M.geometricDivisorLine D.val))
    (κ : F₀ˣ) (ordκ : ∀ w : Place Qbar Fbar, w.ord (ι κ.val) = 2 * D.val w) :
    ∃ φ : ↥F₀ ≃+* (Xint).functionField,
      (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
      (∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
        M.geometricFibreModel.ffEquiv (ι u)) ∧
      ∃ a : ℚˣ, let y := φ (algebraMap ℚ F₀ a.val * κ.val)
                IsFinite (genericMap y).fromNormalization ∧ Etale (genericMap y).fromNormalization := by
  obtain ⟨φ,base,field,a,charts⟩ := M.exists_square_charts_of_geometric_divisor_line odd L line pairing special D geom κ ordκ
  exact ⟨φ,base,field,a,finite_etale_of_local_square_charts N charts⟩

variable (N)

set_option backward.isDefEq.respectTransparency.types false in
/-- Every prescribed rational radicand for a nonzero torsion class reducing
to zero admits a single rational twist with local square charts. -/
theorem jZero_square_charts_of_dyadic_radicand (odd : ¬ 2 ∣ N)
    (A : ValuationSubring Qbar) (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (nonzero : Pic0.mk D ≠ 0) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • Pic0.mk D = Pic0.mk D)
    (torsion : IsOfFinAddOrder (Pic0.mk D)) (red : reductionModL A N (Pic0.mk D) = 0)
    (κ : F₀ˣ) (ordκ : ∀ w : Place Qbar Fbar, w.ord (ι κ.val) = 2 * D.val w) :
    ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧
      ∃ φ : ↥F₀ ≃+* (Xint).functionField,
        (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
        (∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
          M.geometricFibreModel.ffEquiv (ι u)) ∧
        ∃ a : ℚˣ, let y := φ (algebraMap ℚ F₀ a.val * κ.val)
                  HasLocalSquareCharts y := by
  obtain ⟨M,hJ,x,_,hsq,hsp,hη,_⟩ := jZero_exists_dyadic_line_bundle_of_divisor N odd A hA D nonzero fixed torsion red
  let E := M.rep.poincare.pullbackAlong x.val
  exact ⟨M,hJ,M.exists_square_charts_of_geometric_divisor_line odd (curveLine E) (E.isInvertible.pullback _)
    (curveLine_square E hsq) ⟨curveLineFibreIso E _ ≪≫ hsp.some⟩ D ⟨curveLineFibreIso E _ ≪≫ hη.some⟩ κ ordκ⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- On the odd-level modular curve over ℤ localized at 2, the
normalization attached to any prescribed rational κ with div κ = 2D
is finite étale after a rational scalar twist, when [D] is a nonzero
rational torsion point reducing to zero. -/
theorem jZero_etale_twist_of_dyadic_radicand (odd : ¬ 2 ∣ N)
    (A : ValuationSubring Qbar) (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (nonzero : Pic0.mk D ≠ 0) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • Pic0.mk D = Pic0.mk D)
    (torsion : IsOfFinAddOrder (Pic0.mk D)) (red : reductionModL A N (Pic0.mk D) = 0)
    (κ : F₀ˣ) (ordκ : ∀ w : Place Qbar Fbar, w.ord (ι κ.val) = 2 * D.val w) :
    ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧
      ∃ φ : ↥F₀ ≃+* (Xint).functionField,
        (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
        (∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
          M.geometricFibreModel.ffEquiv (ι u)) ∧
        ∃ a : ℚˣ, let y := φ (algebraMap ℚ F₀ a.val * κ.val)
                  IsFinite (genericMap y).fromNormalization ∧ Etale (genericMap y).fromNormalization := by
  obtain ⟨M,hJ,φ,base,field,a,charts⟩ := jZero_square_charts_of_dyadic_radicand N odd A hA D nonzero fixed torsion red κ ordκ
  exact ⟨M,hJ,φ,base,field,a,finite_etale_of_local_square_charts N charts⟩

open Polynomial in
/-- Every nonzero rational point in the torsion reduction kernel gives
both its prescribed half-divisor class and a geometrically irreducible
quadratic radicand whose scalar twist has finite étale normalization. -/
theorem jZero_exists_etale_dyadic_radicand (odd : ¬ 2 ∣ N)
    (A : ValuationSubring Qbar) (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (z : JZero N) (nz : z ≠ 0) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ (D : Divisor.degZero (K := Qbar) (F := ↥Fbar)) (κ : F₀ˣ), Pic0.mk D = z ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
      (∀ w : Place Qbar Fbar, w.ord (ι κ.val) = 2 * D.val w) ∧
      (∀ a : Qbarˣ, Irreducible (Polynomial.X^2 - C (algebraMap Qbar Fbar a.val * ι κ.val))) ∧
      ∃ (M : LevelModel N 2 A) (φ : ↥F₀ ≃+* (Xint).functionField) (a : ℚˣ),
        M.toLevelData.IsJacobian ∧
        (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
        (∀ u : F₀, (rationalPullback M.geometricFibreProjection M.geometricFibreProjection_genericPoint).hom (φ u) =
          M.geometricFibreModel.ffEquiv (ι u)) ∧
        let y := φ (algebraMap ℚ F₀ a.val * κ.val)
        IsFinite (genericMap y).fromNormalization ∧ Etale (genericMap y).fromNormalization := by
  obtain ⟨D,hD,inv,u,un,ordU,irr⟩ := jZero_exists_dyadic_radicand N odd A hA z nz fixed torsion red
  let κ := Units.mk0 u un
  obtain ⟨M,hJ,φ,base,field,a,cover⟩ := jZero_etale_twist_of_dyadic_radicand N odd A hA D
    (hD ▸ nz) (hD ▸ fixed) (hD ▸ torsion) (hD ▸ red) κ ordU
  exact ⟨D,κ,hD,inv,ordU,irr,M,φ,a,hJ,base,field,cover⟩

end ModularCurve

