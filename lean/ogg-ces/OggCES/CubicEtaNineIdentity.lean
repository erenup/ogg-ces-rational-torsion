import OggCES.CubicEtaNineRational
import OggCES.CubicRationalFactors

/-! # The quartic relation between t₉ and the two rational eta factors -/

noncomputable section
namespace OggCES.J0.CubicDescent
open ModularForm UpperHalfPlane IntegralFourier CongruenceFourier CubicCharacter

private theorem analytic_quartic (z : ℍ) :
    etaNine z^4 = etaQuotient z^3 * etaQuotient (dilatePoint 3 (by decide) z)^3 := by
  have nz : eta (3*(z : ℂ)) ≠ 0 := eta_ne_zero (dilatePoint 3 (by decide) z).im_pos
  change ((eta (z : ℂ)/eta (9*z))^3)^4 =
    ((eta (z : ℂ)/eta (3*z))^4)^3 * ((eta (3*z)/eta (3*(3*z)))^4)^3
  rw [show 3*(3*(z : ℂ)) = 9*z by ring]
  simp only [← pow_mul]
  change _ = (eta (z : ℂ)/eta (3*z))^12 * (eta (3*z)/eta (9*z))^12
  rw [← mul_pow, div_mul_div_cancel₀ nz]

private theorem generator_quartic (i : TowerGenerator) (eqH : i.f = etaNine) :
    i.value^4 = etaGenerator.value^3 * (etaGenerator.multiply (by decide : 0 < 3)).value^3 := by
  let j := etaGenerator.multiply (by decide : 0 < 3)
  let s : Fin 3 → TowerGenerator := ![i, etaGenerator, j]
  let P : MvPolynomial (Fin 3) ℤ := (.X 0)^4 - (.X 1)^3 * (.X 2)^3
  have eval_zero (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (s k).f z) P = 0 := by
    have ej : j.f z = etaQuotient (dilatePoint 3 (by decide) z) :=
      congrFun (TowerGenerator.multiply_function (by decide : 0 < 3) etaGenerator) z
    have eb : etaGenerator.f z = etaQuotient z := rfl
    simpa [s, P, eqH, ej, eb] using sub_eq_zero.mpr (analytic_quartic z)
  have rel := (TowerGenerator.relation_order_iff s P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun w ↦ eval_zero (ofComplex w))
  simpa [s, P, sub_eq_zero, j] using rel

/-- In the rational function field of X₀(3M), t₉(z)⁴ equals u_b(z) times u_b(3z). -/
theorem rationalEtaNine_fourth {M : ℕ} (mp : 0 < M) (three : 3 ∣ M) :
    let np := Nat.mul_pos (by decide : 0 < 3) mp
    let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
    (rationalEtaNine np nine).toMul.val^4 = rationalEtaCube np (dvd_mul_right 3 M) *
      degeneracy (by decide : 3 ≠ 0) (dvd_refl (3*M)) (rationalEtaCube mp three) := by
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let t := rationalEtaNine np nine
  obtain ⟨i, eqH, ev⟩ := (rationalEtaNine_spec np nine).1
  have di : fieldEmbedding (3*M) (degeneracy tp.ne' (dvd_refl (3*M)) (rationalEtaCube mp three)) =
      towerMultiply tp (fieldEmbedding M (rationalEtaCube mp three)) :=
    (multiply_degeneracy tp (dvd_refl (3*M)) _).symm
  change t.toMul.val^4 = _
  apply (fieldEmbedding (3*M)).injective
  change i.value = fieldEmbedding (3*M) t.toMul.val at ev
  rw [map_pow, map_mul, ← ev, embedding_etaCube, di, embedding_etaCube, map_pow, towerMultiply_generator]
  exact generator_quartic i eqH

end OggCES.J0.CubicDescent

