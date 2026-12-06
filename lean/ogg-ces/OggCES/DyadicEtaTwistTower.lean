import OggCES.DyadicEtaCubeCongruence
import OggCES.DyadicEtaTwistFourier

/-! # Weight-zero eta twists in the arithmetic congruence tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter UpperHalfPlane ModularForm CongruenceSubgroup CongruenceFourier
  CubicDescent CubicCharacter IntegralFourier FourierDivisor TraceCongruence
open scoped MatrixGroups Manifold Topology

theorem etaTwist_eq_product {N : ℕ} (c : ℕ → ℤ) (weight : ∑ d ∈ N.divisors, c d = 0) (z : ℍ) :
    etaTwist N c z = ∏ d ∈ N.divisors, cubeEta d z ^ (-c d) := by
  have term (d : ℕ) : cubeEta d z ^ (-c d) =
      eta ((d:ℂ)*z) ^ (3*c d) / eta z ^ (3*c d) := by
    simp only [cubeEta,etaRatio,zpow_neg,inv_div,div_zpow,
      ← zpow_natCast,← zpow_mul,Nat.cast_ofNat]
  rw [Finset.prod_congr rfl (fun d _ ↦ term d),Finset.prod_div_distrib,
    ← zpow_sum_eq_prod _ _ _ (eta_ne_zero z.im_pos),← Finset.mul_sum,weight,mul_zero,zpow_zero,div_one]
  rfl

theorem etaTwist_principal {N : ℕ} (odd : Odd N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) {g : SL(2,ℤ)} (hg : g ∈ Gamma (4*N)) (z : ℍ) :
    etaTwist N c (g • z) = etaTwist N c z := by
  rw [etaTwist_eq_product c weight,etaTwist_eq_product c weight]
  apply Finset.prod_congr rfl
  intro d hd
  let : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  have lev := Nat.dvd_of_mem_divisors hd
  rw [cubeEta_principal (odd.of_dvd_nat lev) (gamma_anti (Nat.mul_dvd_mul_left 4 lev) hg)]

/-- The eighth power lies in the rational function field of X₀(N),
is a modular unit there, and has the stated order at infinity. -/
theorem etaTwist_eighth_rational {N : ℕ} (np : 0 < N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f ((etaTwist N c)^8) ∧
      openDivisor np.ne' f = 0 ∧ cuspOrder f = twistOrder N c := by
  let r := fun d ↦ 24*c d
  have pow : (etaTwist N c)^8 = etaProduct N r := by
    funext z
    change (∏ d ∈ N.divisors, eta ((d:ℂ)*z) ^ (3*c d))^8 = _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro d _
    rw [← zpow_natCast,← zpow_mul]
    congr 1
    dsimp [r]
    ring
  have ord : ∑ d ∈ N.divisors, (d:ℤ)*r d = 24*twistOrder N c := by
    rw [twistOrder,Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by dsimp [r]; ring
  rw [pow]
  exact eta_unit_with_order np r _ ord
    (etaProduct_invariant N r (by simp [r,← Finset.mul_sum,weight]) (fun d ↦ ⟨_,rfl⟩))
    (fun g ↦ (etaProduct_order_at_gammaZero_cusp N np g c weight).1)

/-- Odd-level eta twists are meromorphic at every cusp, including the ones
where the individual factors have fractional order at the Γ₀(N) width. -/
theorem etaTwist_congruence {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) : IsCongruenceMeromorphicFunction (etaTwist N c) := by
  let F := etaTwist N c
  have analytic (z : ℍ) : AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (etaProduct_holomorphic N _)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have mp : 0 < 4*N := Nat.mul_pos (by decide) np
  let : NeZero (4*N) := ⟨mp.ne'⟩
  refine ⟨⟨4*N,mp,fun g hg ↦ funext fun z ↦ by
    simpa [SL_slash_apply] using etaTwist_principal odd c weight hg z⟩,
    fun z ↦ (analytic z).meromorphicAt,fun g ↦ ?_⟩
  obtain ⟨_,⟨i,shape,_⟩,_,_⟩ := etaTwist_eighth_rational np c weight
  have normal : MeromorphicNFOn (F ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    fun w hw ↦ (analytic ⟨w,hw⟩).meromorphicNFAt
  have same : (fun z : ℍ ↦ ((F ∘ ofComplex)^8) (z:ℂ)) = i.f := by
    rw [shape]
    funext z
    simp [F]
  have result := meromorphicRoot_at_all_cusps (R:=F ∘ ofComplex) (f:=(F ∘ ofComplex)^8)
    (by decide : 0 < 8) normal (fun _ ↦ Filter.EventuallyEq.rfl) (inferInstance : (Gamma (4*N)).FiniteIndex)
    (fun a ha z ↦ by simpa using etaTwist_principal odd c weight ha z)
    (fun a ↦ by rw [same]; exact i.modular.2.2 a) g
  simpa using result

def twistGenerator {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) : TowerGenerator where
  width := 8
  f := etaTwist N c
  modular := etaTwist_congruence np odd c weight
  fourier := specialize ℂ (twistFraction N c)
  represents := etaTwist_represents N c

theorem twistGenerator_fixed {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (twistGenerator np odd c w).value.val = (twistGenerator np odd c w).value.val := by
  have eqn : (twistGenerator np odd c w).value.val =
      laurentAt (w:=8) (by decide) (JFourier.asLaurent ℂ (twistFraction N c)) := (laurentAt_classical _ _).symm
  rw [eqn,laurentAt_galois,← FourierBaseChange.coefficients_asLaurent ℂ,FourierGalois.act_rational]

end OggCES.J0.DyadicCharacter

