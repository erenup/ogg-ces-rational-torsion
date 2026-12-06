import OggCES.DyadicEtaDilationUnits
import OggCES.DyadicEtaTwistTower
import OggCES.CubicRationalFactors
import OggCES.TowerInteriorGerms
import Mathlib.Algebra.Group.Pi.Units

/-! # Identifying a dilated eta quotient in the rational function field -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter Function UpperHalfPlane ModularForm CongruenceFourier CubicCharacter IntegralFourier
open scoped Topology

theorem eta_twist_dilation_product {S N : ℕ} (sp : 0 < S) (c : ℕ → ℤ) (z : ℍ) :
    etaTwist N c z = (∏ d : LevelDivisors N,
      (etaRatio S (dilatePoint d.val (Nat.pos_of_mem_divisors d.property) z)^3)^(c d.val)) *
        etaTwist N c (dilatePoint S sp z) := by
  let F (d : ℕ) := eta ((d : ℂ)*z)^(3*c d)
  let G (d : ℕ) := eta ((d : ℂ)*(dilatePoint S sp z : ℂ))^(3*c d)
  have term (d : LevelDivisors N) :
      (etaRatio S (dilatePoint d.val (Nat.pos_of_mem_divisors d.property) z)^3)^(c d.val) =
        F d.val / G d.val := by
    have comm : (S : ℂ)*(dilatePoint d.val (Nat.pos_of_mem_divisors d.property) z : ℂ) =
        (d.val : ℂ)*(dilatePoint S sp z : ℂ) := by
      change (S : ℂ)*(d.val*z) = (d.val : ℂ)*(S*z)
      ring
    simp only [F, G, etaRatio, comm, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, div_zpow]
    rfl
  rw [Finset.prod_congr rfl (fun d _ ↦ term d), Finset.prod_div_distrib,
    Finset.prod_coe_sort (s := N.divisors) (f := F), Finset.prod_coe_sort (s := N.divisors) (f := G)]
  exact (div_mul_cancel₀ _ (etaProduct_ne_zero N (fun d ↦ 3*c d) (dilatePoint S sp z))).symm

/-- The rational eta unit from the individual degeneracy maps gives exactly the missing
factor between the twist and its dilation in the full arithmetic tower. -/
theorem eta_dilation_unit_identity {S N L : ℕ} (sp : 0 < S) (np : 0 < N) (odd : Odd N)
    (level : S*N ∣ L) (u : Functions S) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (rep : RationalUnit.RepresentsUnit u (fun z ↦ etaRatio S z^3)) :
    (twistGenerator np odd c w).value = fieldEmbedding L (etaDilationUnit level u c).toMul.val *
      towerMultiply sp (twistGenerator np odd c w).value := by
  classical
  obtain ⟨i, hi, vi⟩ := rep
  let z : ℍ := ⟨Complex.I, by simp⟩
  let E := ((DiscCenter.germs (z : ℂ)).subtype.comp (interiorGerm z)).comp (fieldEmbedding L)
  let Q : (ℂ → ℂˣ) →* (Germ (𝓝[≠] (z : ℂ)) ℂ)ˣ :=
    (Units.map (Germ.coeMulHom _)).comp MulEquiv.piUnits.symm.toMonoidHom
  let B (d : LevelDivisors N) (q : ℂ) : ℂˣ :=
    let p := dilatePoint d.val (Nat.pos_of_mem_divisors d.property) (ofComplex q)
    Units.mk0 (etaRatio S p^3) (pow_ne_zero _ (div_ne_zero (eta_ne_zero p.im_pos)
      (eta_ne_zero (dilatePoint S sp p).im_pos)))
  have each (d : LevelDivisors N) : Units.map E.toMonoidHom
      (dilatedUnit (Nat.pos_of_mem_divisors d.property) (eta_dilation_level level d) u).toMul = Q (B d) := by
    apply Units.ext
    change (interiorGerm z ((rationalFixedEmbedding L (degeneracy _ _ u.toMul.val)).val)).val = _
    rw [← multiply_degeneracy, ← vi, towerMultiply_generator, interiorGerm_generator]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro q
    change (i.multiply _).f (ofComplex q) = _
    rw [TowerGenerator.multiply_function]
    exact congrFun hi _
  have prod : Units.map E.toMonoidHom (etaDilationUnit level u c).toMul =
      Q (∏ d : LevelDivisors N, (B d)^(c d.val)) := by
    simp only [etaDilationUnit, toMul_sum, toMul_zsmul, map_prod, map_zpow, each]
  apply (interiorGerm z).injective
  rw [map_mul, towerMultiply_generator, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  change _ = (Units.map E.toMonoidHom (etaDilationUnit level u c).toMul).val * _
  rw [prod]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro q
  change etaTwist N c (ofComplex q) =
    (((∏ d : LevelDivisors N, (B d)^(c d.val)) q : ℂˣ) : ℂ) *
      ((twistGenerator np odd c w).multiply sp).f (ofComplex q)
  rw [TowerGenerator.multiply_function]
  simpa only [Finset.prod_apply, Pi.pow_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, B,
    comp_apply, Units.val_mk0, twistGenerator] using eta_twist_dilation_product (N := N) sp c (ofComplex q)

end OggCES.J0.DyadicCharacter

