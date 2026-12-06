import OggCES.CubicDilatedGamma
import OggCES.CubicEtaModularUnits
import OggCES.CubicInteriorOrders

/-! # The eta unit (η(3z)/η(9z))⁴ at levels divisible by 27 -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter IntegralFourier CongruenceFourier CongruenceSubgroup FourierDivisor ModularGroup

private theorem eta_fixed {M : ℕ} (nine : 9 ∣ M) : etaGenerator.value ∈ slashFixed (descentSubgroup M 3) := by
  intro g hg
  have c : (9 : ℤ) ∣ g 1 0 := (Int.natCast_dvd_natCast.mpr nine).trans (GoodHecke.lower_iff.mp hg.1)
  let k : Gamma0 3 := ⟨g, GoodHecke.lower_iff.mpr ((by decide : (3 : ℤ) ∣ 9).trans c)⟩
  have cb : ((g 1 0 / 3 : ℤ) : ZMod 3) = 0 := by
    obtain ⟨t, ht⟩ := c
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨t, by omega⟩
  have character : thetaB k = 1 := by
    change exponentRoot (combination (M:=3) (by decide) dvd_rfl (-1) (-1) k) = 1
    rw [← map_one exponentRoot]
    apply congrArg exponentRoot
    apply Multiplicative.toAdd.injective
    rw [combination_apply, toAdd_one]
    change (-1 : ZMod 3)*((g 0 1 : ZMod 3)*g 1 1) + (-1)*(((g 1 0 / 3 : ℤ) : ZMod 3)*g 0 0) = 0
    rw [hg.2, cb]
    ring
  change modularSlash k.val etaGenerator.value = _
  rw [etaGenerator_slash, character, map_one, one_mul]

/-- A translation eigenfunction with a cubic scalar eigenvalue has trivial c_T.
The requisite cube root of the scalar belongs to the field of algebraic constants. -/
theorem trivial_character_of_scalar_translate (M : ℕ) {x : tower} (nx : x ≠ 0) (u : MuThree)
    (tr : modularGroupAction T x = towerScalar u*x) : IsTranslationCharacter M x 1 := by
  let c : algebraicClosure ℚ ℂ := ⟨(u.val : ℂ), by
    apply mem_algebraicClosure_iff.mpr
    apply (constant_mem_tower_iff _).mp
    rw [← towerScalar_val]
    exact (towerScalar u).property⟩
  let _ : IsAlgClosed (algebraicClosure ℚ ℂ) := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 3)
  let y := (constantGenerator b).value
  refine ⟨y, ?_, ?_⟩
  · rw [tr, mul_div_cancel_right₀ _ nx]
    apply Subtype.ext
    change y.val^3 = (towerScalar u).val
    rw [towerScalar_val, show y.val = HahnSeries.C (b : ℂ) from constantGenerator_val b, ← map_pow]
    exact congrArg HahnSeries.C (congrArg Subtype.val hb)
  · intro k
    change modularSlash k.val⁻¹ y = towerScalar 1*y
    rw [map_one, one_mul]
    exact constant_mem_levelOne b k.val⁻¹ trivial

/-- The indicated analytic eta quotient defines a rational modular unit v on X₀(3M).
Its cube equals the dilation of u_b, and its translation character is trivial. -/
theorem deep_eta_unit {M : ℕ} (mp : 0 < M) (nine : 9 ∣ M) :
    let tp : 0 < 3 := by decide
    let np := Nat.mul_pos tp mp
    ∃ v : Functions (3*M), openDivisor np.ne' v = 0 ∧
      fieldEmbedding (3*M) v.toMul.val = towerMultiply tp etaGenerator.value ∧
      v.toMul.val^3 = degeneracy tp.ne' (dvd_refl (3*M)) (rationalEtaCube mp ((by decide : 3 ∣ 9).trans nine)) ∧
      IsTranslationCharacter M (ParabolicNorm.dividedUnit tp v).val 1 := by
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  have three : 3 ∣ M := (by decide : 3 ∣ 9).trans nine
  have rational (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : towerGalois σ etaGenerator.value = etaGenerator.value :=
    Subtype.ext (etaQuotient_expansion.fixed_coefficients etaQuotient_modular (complexLift σ).toRingEquiv)
  obtain ⟨a,ha⟩ := (gammaZero_rational_fixed np (towerMultiply tp etaGenerator.value)).mp
    ⟨multiply_fixed tp (eta_fixed nine), fun σ ↦ congrArg Subtype.val
      ((galois_multiply tp σ _).trans (congrArg (towerMultiply tp) (rational σ)))⟩
  have val : fieldEmbedding (3*M) a = towerMultiply tp etaGenerator.value := ha
  have na : a ≠ 0 := fun z ↦ ((map_ne_zero _).mpr etaGenerator_ne_zero) (val.symm.trans (by rw [z, map_zero]))
  let v : Functions (3*M) := Additive.ofMul (Units.mk0 a na)
  have power : a^3 = degeneracy tp.ne' (dvd_refl (3*M)) (rationalEtaCube mp three) := by
    apply (fieldEmbedding (3*M)).injective
    rw [map_pow, val, ← map_pow, ← embedding_etaCube mp three]
    exact multiply_degeneracy tp (dvd_refl (3*M)) _
  obtain ⟨u, eu, du⟩ := rationalEtaCube_modular_unit mp three
  let δ := (Units.map (degeneracy tp.ne' (dvd_refl (3*M))).toMonoidHom).toAdditive
  have eqn : 3 • v = δ u := by
    apply Additive.toMul.injective
    apply Units.ext
    change a^3 = degeneracy tp.ne' (dvd_refl (3*M)) u.toMul.val
    rw [eu, power]
  refine ⟨v, ?_, val, power, ?_⟩
  · have ed := congrArg (openDivisor np.ne') eqn
    change openDivisor np.ne' (3 • v) = openDivisor np.ne' (δ u) at ed
    rw [map_nsmul, show openDivisor np.ne' (δ u) = 0 by rw [Degeneracy.pull_principal mp.ne' np.ne', du, map_zero]] at ed
    ext w
    have h := DFunLike.congr_fun ed w
    change (3 : ℕ) • (openDivisor np.ne' v) w = (0 : ℤ) at h
    change (openDivisor np.ne' v) w = 0
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  · change IsTranslationCharacter M (towerDivide tp (fieldEmbedding (3*M) a)) 1
    rw [val, towerDivide_multiply]
    apply trivial_character_of_scalar_translate M etaGenerator_ne_zero (thetaB (translation 3)⁻¹)
    exact etaGenerator_slash (translation 3)⁻¹

end OggCES.J0.CubicDescent

