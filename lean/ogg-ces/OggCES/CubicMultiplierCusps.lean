import OggCES.TernaryAnalyticCharacters
import OggCES.ActualIntegralUnitComparison

/-! # Congruence modularity of the analytic cubic multipliers

The j-root has meromorphic germs at every cusp because its cube is j.
The sixth power of the eta multiplier is a quotient of discriminants,
whose cusp orders are already known at every level-three cusp. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open CongruenceFourier CongruenceSubgroup TraceCongruence UpperHalfPlane ModularForm
  EisensteinSeries Function Filter
open scoped MatrixGroups Manifold Topology

private theorem congruent_of_power {M n : ℕ} (pos : 0 < M) (degree : 0 < n)
    (F : ℍ → ℂ) (hol : MDiff F) (fixed : ∀ g ∈ Gamma M, ∀ z : ℍ, F (g • z) = F z)
    (power : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w ((F^n) ∣[(0:ℤ)] g)) :
    IsCongruenceMeromorphicFunction F := by
  let _ : NeZero M := ⟨pos.ne'⟩
  have analytic (z : ℍ) : AnalyticAt ℂ (F ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  refine ⟨⟨M,pos,fun g hg ↦ funext fun z ↦ by simpa [SL_slash_apply] using fixed g hg z⟩,
    fun z ↦ (analytic z).meromorphicAt, fun g ↦ ?_⟩
  have normal : MeromorphicNFOn (F ∘ ofComplex) {z | 0 < z.im} :=
    fun z hz ↦ (analytic ⟨z,hz⟩).meromorphicNFAt
  have same : (fun z : ℍ ↦ ((F ∘ ofComplex)^n) (z:ℂ)) = F^n := by funext z; simp
  have result := meromorphicRoot_at_all_cusps (R:=F ∘ ofComplex) (f:=(F ∘ ofComplex)^n)
    degree normal (fun _ ↦ Filter.EventuallyEq.rfl) (inferInstance : (Gamma M).FiniteIndex)
    (fun a ha z ↦ by simpa using fixed a ha z) (fun a ↦ by rw [same]; exact power a) g
  simpa using result

theorem gammaTwo_modular : IsCongruenceMeromorphicFunction gammaTwo := by
  have prod : gammaTwo = (fun z : ℍ ↦ E₄ z) * etaProduct 1 (fun _ ↦ (-8:ℤ)) := by
    funext z
    simp [gammaTwo,etaProduct,div_eq_mul_inv]
  have hol : MDiff gammaTwo := prod ▸ (ModularFormClass.holo E₄).mul (etaProduct_holomorphic 1 _)
  apply congruent_of_power (M:=3) (n:=3) (by decide) (by decide) gammaTwo hol
    (fun _ hg ↦ gammaTwo_principal_invariant hg)
  intro g
  have jf : (dilatedJGenerator 1 one_pos).f = analyticJ := by
    funext z
    change analyticJ (dilatePoint 1 one_pos z) = analyticJ z
    apply congrArg analyticJ
    apply UpperHalfPlane.ext
    simp [dilatePoint]
  rw [show gammaTwo^3 = analyticJ from funext gammaTwo_cube, ← jf]
  exact (dilatedJGenerator 1 one_pos).modular.2.2 g

private def weights (d : ℕ) : ℤ := if d = 1 then 1 else -1

private theorem divs : (3:ℕ).divisors = {1,3} := by decide

private theorem etaQuotient_product : etaQuotient = etaProduct 3 (fun d ↦ 4*weights d) := by
  funext z
  norm_num [etaQuotient,etaProduct,divs,weights,div_pow,div_eq_mul_inv,mul_pow]

private theorem etaQuotient_sixth : etaQuotient^6 = etaProduct 3 (fun d ↦ 24*weights d) := by
  funext z
  norm_num [etaQuotient,etaProduct,divs,weights,div_pow,div_eq_mul_inv,mul_pow,← pow_mul]

theorem etaQuotient_modular : IsCongruenceMeromorphicFunction etaQuotient := by
  have hol : MDiff etaQuotient := etaQuotient_product ▸ etaProduct_holomorphic 3 _
  apply congruent_of_power (M:=9) (n:=6) (by decide) (by decide) etaQuotient hol
  · intro g hg z
    have h3 := gamma_anti (show 3 ∣ 9 by decide) hg
    exact etaQuotient_principal_invariant ⟨g,Gamma0_mem.mpr (Gamma_mem.mp h3).2.2.1⟩ hg z
  · intro g
    let w := gammaZeroCuspWidth 3 g
    have pos : 0 < w := Nat.div_pos (Nat.le_of_dvd (by decide : 0<3) (Nat.gcd_dvd_left ..))
      (Nat.gcd_pos_of_pos_left _ (by decide : 0<3))
    have inv : ∀ a ∈ Gamma0 3, ∀ z : ℍ, (etaQuotient^6) (a • z) = (etaQuotient^6) z := by
      intro a ha z
      change etaQuotient (a • z)^6 = etaQuotient z^6
      rw [show (6:ℕ) = 3*2 by decide, pow_mul, pow_mul, etaQuotient_cube_invariant ⟨a,ha⟩ z]
    refine ⟨w,pos,?_⟩
    rw [show (etaQuotient^6) ∣[(0:ℤ)] g = (fun z : ℍ ↦ (etaQuotient^6) (g • z)) by
      funext z; simp [SL_slash_apply]]
    apply meromorphicInParameter_of_cuspFunction pos (RationalUnit.cuspPeriod (by decide : 0<3) inv g)
    rw [etaQuotient_sixth]
    exact (etaProduct_order_at_gammaZero_cusp 3 (by decide) g weights (by norm_num [divs,weights])).1

end OggCES.J0.CubicCharacter
