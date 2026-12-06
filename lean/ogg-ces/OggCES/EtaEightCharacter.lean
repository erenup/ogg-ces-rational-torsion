import OggCES.CubicMultiplierGenerators
import OggCES.ContinuationModularity
import OggCES.CDTIharaAmalgam

/-! # The weight-four multiplier of η⁸ and congruent dilations -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open UpperHalfPlane Function ModularForm EisensteinSeries AlgebraicContinuation Matrix CongruenceSubgroup
open scoped MatrixGroups Manifold

private def etaEight : holFunctions :=
  ⟨fun z ↦ eta z ^ 8, by
    have eqn : (fun z : ℍ ↦ eta z ^ 8) = etaProduct 1 (fun _ ↦ (8:ℤ)) := by
      funext z
      simp [etaProduct]
    change MDiff (fun z : ℍ ↦ eta z ^ 8)
    rw [eqn]
    exact etaProduct_holomorphic 1 _⟩

private def gammaHol : holFunctions :=
  ⟨gammaTwo, by
    have eqn : gammaTwo = (fun z : ℍ ↦ E₄ z) * etaProduct 1 (fun _ ↦ (-8:ℤ)) := by
      funext z
      simp [gammaTwo,etaProduct,div_eq_mul_inv]
    rw [eqn]
    exact (ModularFormClass.holo E₄).mul (etaProduct_holomorphic 1 _)⟩

private theorem recovers_eisenstein : etaEight.val * gammaHol.val = (fun z : ℍ ↦ E₄ z) := by
  funext z
  change eta z^8 * (E₄ z / eta z^8) = E₄ z
  rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ (eta_ne_zero z.im_pos))]

private theorem gammaHol_ne_zero : gammaHol ≠ 0 := by
  intro zero
  apply E_ne_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩
  ext z
  have e := congrFun recovers_eisenstein z
  simpa [zero] using e.symm

/-- This transformation holds at the elliptic zeros of E₄ as well. We
cancel γ₂ in the integral domain of holomorphic functions on ℍ. -/
theorem eta_eighth_transform (g : SL(2,ℤ)) (z : ℍ) :
    ((thetaTwo g).val : ℂ) * eta ((g • z : ℍ):ℂ)^8 =
      ((g 1 0 : ℂ)*z + g 1 1)^4 * eta z^8 := by
  let c : ℂ := (thetaTwo g).val
  let B : holFunctions := ⟨fun w ↦ c * (etaEight.val ∣[(4:ℤ)] g) w,
    mdifferentiable_const.mul (etaEight.property.slash 4 (g : GL (Fin 2) ℝ))⟩
  have prod : B*gammaHol = etaEight*gammaHol := by
    apply Subtype.ext
    funext w
    change (c*(etaEight.val ∣[(4:ℤ)] g) w)*gammaTwo w = (etaEight.val * gammaHol.val) w
    calc (c*(etaEight.val ∣[(4:ℤ)] g) w)*gammaTwo w =
            (etaEight.val ∣[(4:ℤ)] g) w * gammaTwo (g • w) := by
              rw [gammaTwo_transform]; dsimp only [c]; ring
         _ = ((etaEight.val * gammaHol.val) ∣[(4:ℤ)] g) w := by
              simp only [SL_slash_apply,Pi.mul_apply]
              change _ = etaEight.val (g • w) * gammaTwo (g • w) * _
              ring
         _ = _ := by
              rw [recovers_eisenstein]
              exact congrFun (E₄.slash_action_eq' _ ⟨g,rfl⟩) w
  have eqn := congrArg (fun a : holFunctions ↦ a.val z) (mul_right_cancel₀ gammaHol_ne_zero prod)
  change c*(etaEight.val ∣[(4:ℤ)] g) z = eta z^8 at eqn
  rw [SL_slash_apply] at eqn
  change c*(eta ((g • z : ℍ):ℂ)^8 * (((g 1 0 : ℂ)*z+g 1 1)^(-4:ℤ))) = eta z^8 at eqn
  have nonzero : (g 1 0 : ℂ)*z + g 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  rw [show (-4:ℤ) = -(4:ℕ) by decide,_root_.zpow_neg,zpow_natCast] at eqn
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 4 nonzero)).mp ((mul_assoc ..).trans eqn) |>.trans (mul_comm ..)

private theorem modulo_three {t : ℕ} {g h : SL(2,ℤ)} (rt : (t : ZMod 3) = 1)
    (rel : DilationRel t g h) : thetaTwo h = thetaTwo g := by
  let π : SL(2,ℤ) →* SL(2,ZMod 3) := SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  obtain ⟨aa,bb,cc,dd⟩ := rel
  have eqn : π h = π g := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (h i j : ZMod 3) = (g i j : ZMod 3)
    fin_cases i <;> fin_cases j
    · exact congrArg (Int.castRingHom (ZMod 3)) aa
    · simp [bb,rt]
    · simpa [rt] using (congrArg (Int.castRingHom (ZMod 3)) cc).symm
    · exact congrArg (Int.castRingHom (ZMod 3)) dd
  have principal : h*g⁻¹ ∈ Gamma 3 := Gamma_mem'.mpr (by change π (h*g⁻¹)=1; rw [map_mul,map_inv,eqn,mul_inv_cancel])
  have e := modular_complex_trivial_on_principal thetaTwo principal
  rwa [map_mul,map_inv,mul_inv_eq_one] at e

theorem eta_ratio_dilated_invariant {t : ℕ} (ht : 0 < t) (rt : (t : ZMod 3) = 1)
    {g h : SL(2,ℤ)} (rel : DilationRel t g h) (z : ℍ) :
    (eta ((g • z : ℍ):ℂ) / eta ((t:ℂ)*(g • z : ℍ)))^8 = (eta z / eta ((t:ℂ)*z))^8 := by
  let w := dilatePoint t ht z
  have eqn := eta_eighth_transform h w
  rw [← CDT.Ihara.dilation_smul ht rel,modulo_three rt rel] at eqn
  have den : (h 1 0 : ℂ)*w + h 1 1 = (g 1 0 : ℂ)*z + g 1 1 := by
    change (h 1 0 : ℂ)*((t:ℂ)*z)+h 1 1 = _
    rw [rel.2.2.1,rel.2.2.2]
    push_cast
    ring
  rw [den] at eqn
  have scale := eta_eighth_transform g z
  have unit : ((thetaTwo g).val : ℂ) ≠ 0 := Units.ne_zero _
  have nd : (g 1 0 : ℂ)*z + g 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  rw [div_pow,div_pow]
  calc _ = (((thetaTwo g).val:ℂ)*eta ((g • z : ℍ):ℂ)^8) /
            (((thetaTwo g).val:ℂ)*eta (dilatePoint t ht (g • z))^8) := (mul_div_mul_left _ _ unit).symm
       _ = _ := by rw [scale,eqn,mul_div_mul_left _ _ (pow_ne_zero _ nd)]; rfl

end OggCES.J0.CubicCharacter
