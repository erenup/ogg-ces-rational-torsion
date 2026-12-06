import OggCES.CubicShallowEtaTransform
import OggCES.CubicEtaCuspOrder

/-! # The rational correcting unit (η(3z)/η(3sz))¹⁶ at levels divisible by 9s -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor CongruenceFourier CubicCharacter ModularForm UpperHalfPlane
  CongruenceSubgroup TernaryUnits ModularGroup
open scoped MatrixGroups

/-- The same rational unit has the prescribed eta representative, order 2(1−s),
and trivial translation character. In particular it corrects the cusp order when s ≡ 2 mod 3. -/
theorem shallow_eta_correction {M s : ℕ} (mp : 0 < M) (sp : 0 < s) (lev : 3*s ∣ M) :
    let tp : 0 < 3 := by decide
    let np := Nat.mul_pos tp mp
    ∃ v : Functions (3*M), openDivisor np.ne' v = 0 ∧
      RationalUnit.RepresentsUnit v (fun z : ℍ ↦ (eta (3*(z:ℂ))/eta (((3*s:ℕ):ℂ)*z))^16) ∧
      cuspOrder v = 2*(1-(s:ℤ)) ∧ IsTranslationCharacter M (ParabolicNorm.dividedUnit tp v).val 1 := by
  let N := 3*M
  let tp : 0 < 3 := by decide
  have np : 0 < N := Nat.mul_pos tp mp
  have large : 9*s ∣ N := by simpa only [N, ← Nat.mul_assoc] using Nat.mul_dvd_mul_left 3 lev
  have m3 : 3 ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right 3 M,np.ne'⟩
  have ms : 3*s ∈ N.divisors := Nat.mem_divisors.mpr ⟨lev.trans (dvd_mul_left M 3),np.ne'⟩
  let a := pair 3 (3*s)
  let r := fun k ↦ 16*a k
  let H := etaProduct N r
  let b := 2*(1-(s:ℤ))
  have analytic : H = fun z : ℍ ↦ (eta (3*(z:ℂ))/eta (((3*s:ℕ):ℂ)*z))^16 := by
    funext z
    simpa [H,r,a] using pair_product m3 ms 16 z
  have inv (g : SL(2,ℤ)) (hg : g ∈ Gamma0 N) (z : ℍ) : H (g • z) = H z := by
    rw [analytic]
    simpa only [show (16 : ℕ) = 8*2 by decide,pow_mul] using
      congrArg (fun x : ℂ ↦ x^2) (shallow_eta_invariant sp large hg z)
  have cube : H^3 = etaProduct N (fun k ↦ 24*(2*a k)) := by
    funext z
    change (∏ k ∈ N.divisors, (eta ((k:ℂ)*z))^(16*a k))^3 = _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro k _
    rw [← zpow_natCast,← zpow_mul]
    congr 1
    ring
  have cs (g : SL(2,ℤ)) : MeromorphicAt (cuspGerm N H g) 0 := by
    apply cusp_of_power np (by decide : 0 < 3) (etaProduct_holomorphic N r) inv g
    rw [cube]
    apply (etaProduct_order_at_gammaZero_cusp N np g (fun k ↦ 2*a k) ?_).1
    rw [← Finset.mul_sum,show ∑ k ∈ N.divisors, a k = 0 from pair_sum m3 ms,mul_zero]
  have ord : ∑ k ∈ N.divisors, (k:ℤ)*r k = 24*b := by
    change ∑ k ∈ N.divisors, (k:ℤ)*(16*pair 3 (3*s) k) = _
    rw [weighted_pair m3 ms (fun k ↦ (k:ℤ)) 16]
    dsimp only [b]
    push_cast
    ring
  obtain ⟨v,rep,dv,ov⟩ := eta_unit_with_order np r b ord inv cs
  refine ⟨v,dv,analytic ▸ rep,ov,?_⟩
  obtain ⟨i,fi,ei⟩ := rep
  have divideF (z : ℍ) : (i.divide tp).f z = (eta z/eta ((s:ℂ)*z))^16 := by
    change i.f (dividePoint tp z) = _
    rw [fi.trans analytic]
    change (eta (3*((z:ℂ)/3))/eta (((3*s:ℕ):ℂ)*((z:ℂ)/3)))^16 = _
    rw [show (3:ℂ)*((z:ℂ)/3) = z by ring,show (((3*s:ℕ):ℂ))*((z:ℂ)/3) = (s:ℂ)*z by push_cast; ring]
  have idiv : (ParabolicNorm.dividedUnit tp v).val = (i.divide tp).value := by
    change towerDivide tp (fieldEmbedding N v.toMul.val) = _
    rw [← show i.value = fieldEmbedding N v.toMul.val from ei, towerDivide_generator]
  let u := thetaTwo (T^(-(s:ℤ))) / thetaTwo T⁻¹
  apply trivial_character_of_scalar_translate M (ParabolicNorm.dividedUnit tp v).ne_zero (u^2)
  rw [idiv]
  apply generator_eigenvalue
  intro z
  rw [divideF,divideF]
  simp only [show (16 : ℕ) = 8*2 by decide,pow_mul,Subgroup.coe_pow,Units.val_pow_eq_pow_val]
  rw [shallow_eta_translation sp z,mul_pow]

end OggCES.J0.CubicDescent
