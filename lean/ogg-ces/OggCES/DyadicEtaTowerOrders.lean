import OggCES.DyadicEtaTwistSlash
import OggCES.DyadicJShiftInterior
import OggCES.DyadicTowerSign

/-! # Orders and slash multipliers of the character representatives -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter UpperHalfPlane ModularForm CongruenceFourier CongruenceSubgroup
  CubicCharacter CubicDescent TernaryUnits IntegralFourier WithZero
open scoped MatrixGroups Topology Manifold

theorem twistGenerator_valuation {N : ℕ} (np : 0<N) (odd : Odd N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d=0) (z : ℍ) : towerValuation z (twistGenerator np odd c w).value=1 := by
  rw [towerValuation_generator]
  have an : AnalyticAt ℂ (etaTwist N c ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (etaProduct_holomorphic N _)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have ord : meromorphicOrderAt (etaTwist N c ∘ ofComplex) (z:ℂ) = 0 := by
    rw [an.meromorphicOrderAt_eq,an.analyticOrderAt_eq_zero.mpr (by
      simpa only [comp_apply,ofComplex_apply,etaTwist] using etaProduct_ne_zero N (fun d ↦ 3*c d) z)]
    rfl
  change DiscCenter.expNegOrder (meromorphicOrderAt (etaTwist N c ∘ ofComplex) (z:ℂ))=1
  rw [ord,← WithTop.coe_zero,DiscCenter.expNegOrder_coe,neg_zero,exp_zero]

def etaAtDivisor {N t : ℕ} (np : 0 < N) (odd : Odd N) (lev : t ∣ N) : TowerGenerator :=
  twistGenerator np odd (pair 1 t) (pair_sum (Nat.mem_divisors.mpr ⟨one_dvd _,np.ne'⟩)
    (Nat.mem_divisors.mpr ⟨lev,np.ne'⟩))

theorem etaAtDivisor_shape {N t : ℕ} (np : 0 < N) (odd : Odd N) (lev : t ∣ N) (z : ℍ) :
    (etaAtDivisor np odd lev).f z = cubeEta t z := by
  have one := Nat.mem_divisors.mpr ⟨one_dvd N,np.ne'⟩
  have top := Nat.mem_divisors.mpr ⟨lev,np.ne'⟩
  calc
    _ = etaProduct N (fun d ↦ ((3:ℕ):ℤ)*pair 1 t d) z := rfl
    _ = (eta (((1:ℕ):ℂ)*z) / eta ((t:ℂ)*z))^((3:ℕ):ℤ) := pair_product one top _ z
    _ = _ := by rw [Nat.cast_one,one_mul,zpow_natCast]; rfl

theorem etaAtDivisor_slash {N t : ℕ} [NeZero t] (np : 0 < N) (odd : Odd N) (lev : t ∣ N)
    (g : Gamma0 N) : (modularSlash g.val (etaAtDivisor np odd lev).value).val =
      HahnSeries.C (etaCubeJacobiCharacter t (gammaAtDivisor lev g) : ℂ) * (etaAtDivisor np odd lev).value.val := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  let c := pair 1 t
  have w : ∑ d ∈ N.divisors, c d = 0 := pair_sum (Nat.mem_divisors.mpr ⟨one_dvd _,np.ne'⟩) (Nat.mem_divisors.mpr ⟨lev,np.ne'⟩)
  have sh (v : ℍ) : etaTwist N c v = cubeEta t v := etaAtDivisor_shape np odd lev v
  have a := etaTwist_transform odd c w g z
  rw [sh,sh] at a
  have b : cubeEta t (g.val • z) = (etaCubeJacobiCharacter t (gammaAtDivisor lev g) : ℂ)*cubeEta t z :=
    eta_cube_jacobi_transformation (odd.of_dvd_nat lev) (gammaAtDivisor lev g) z
  have val := mul_right_cancel₀ (cubeEta_ne_zero (NeZero.pos t) z) (a.symm.trans b)
  rw [etaAtDivisor,twistGenerator_slash,Subfield.coe_mul,constantGenerator_val]
  change HahnSeries.C (twistCharacter N c g : ℂ)*_ = _
  rw [val]

theorem gammaThreeTower_order (z : ℍ) : -log (towerValuation z gammaThreeTower) =
    if analyticJ z = 1728 then 1 else 0 := by
  have o := interior_order_jMinus1728 one_pos z
  rw [← gammaThreeTower_sq,map_pow,log_pow,nsmul_eq_mul] at o
  by_cases e : analyticJ z = 1728
  · rw [if_pos e] at o ⊢
    change -(2*log (towerValuation z gammaThreeTower)) = 2 at o
    omega
  · rw [if_neg e] at o ⊢
    change -(2*log (towerValuation z gammaThreeTower)) = 0 at o
    omega

theorem gammaThreeTower_nonzero : gammaThreeTower ≠ 0 := by
  intro e
  have h := gammaThreeTower_sq 1
  exact (map_ne_zero _).mpr (jMinus1728 1).toMul.ne_zero (h.symm.trans (by rw [e]; norm_num))

/-- The actual coefficientwise rational element γ₃ᵇ εₜ of the congruence tower. -/
def characterRepresentative {N t : ℕ} (np : 0<N) (odd : Odd N) (lev : t ∣ N) (b : ℕ) : tower :=
  gammaThreeTower^b * (etaAtDivisor np odd lev).value

theorem characterRepresentative_fixed {N t : ℕ} (np : 0<N) (odd : Odd N) (lev : t ∣ N) (b : ℕ) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (characterRepresentative np odd lev b).val = (characterRepresentative np odd lev b).val := by
  change coefficientEquiv σ (gammaThreeTower.val^b * (twistGenerator np odd _ _).value.val) = _
  rw [map_mul,map_pow,gammaThreeTower_rational,twistGenerator_fixed]
  rfl

theorem characterRepresentative_nonzero {N t : ℕ} (np : 0<N) (odd : Odd N) (lev : t ∣ N) (b : ℕ) :
    characterRepresentative np odd lev b ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero b gammaThreeTower_nonzero) ?_
  intro e
  have one := twistGenerator_valuation np odd (pair 1 t) (pair_sum (Nat.mem_divisors.mpr ⟨one_dvd _,np.ne'⟩)
    (Nat.mem_divisors.mpr ⟨lev,np.ne'⟩)) (⟨Complex.I,by simp⟩ : ℍ)
  change towerValuation _ (etaAtDivisor np odd lev).value=1 at one
  rw [e,map_zero] at one
  exact zero_ne_one one

theorem characterRepresentative_order {N t : ℕ} (np : 0<N) (odd : Odd N) (lev : t ∣ N) (b : ℕ) (z : ℍ) :
    -log (towerValuation z (characterRepresentative np odd lev b)) = if analyticJ z=1728 then (b:ℤ) else 0 := by
  have h : towerValuation z (etaAtDivisor np odd lev).value=1 := twistGenerator_valuation np odd _ _ z
  rw [characterRepresentative,map_mul,h,mul_one,map_pow,log_pow,nsmul_eq_mul,← mul_neg, gammaThreeTower_order]
  split <;> simp

theorem characterRepresentative_slash {N t : ℕ} [NeZero t] (np : 0<N) (odd : Odd N) (lev : t ∣ N)
    (b : ℕ) (g : Gamma0 N) : (modularSlash g.val (characterRepresentative np odd lev b)).val =
      HahnSeries.C (((signCharacter ℂ g.val)^b * etaCubeJacobiCharacter t (gammaAtDivisor lev g) : ℂˣ) : ℂ) *
        (characterRepresentative np odd lev b).val := by
  have sig : (signCharacter tower g.val : tower).val = HahnSeries.C (signCharacter ℂ g.val : ℂ) := by
    change (-1:PuiseuxAmbient)^(quarticExponent g.val).val = HahnSeries.C ((-1:ℂ)^(quarticExponent g.val).val)
    rw [map_pow,map_neg,map_one]
  have cp (x : tower) (n : ℕ) : (x^n).val = x.val^n := rfl
  simp only [characterRepresentative,map_mul,map_pow,gammaThreeTower_transform,Subfield.coe_mul,cp,
    sig,etaAtDivisor_slash np odd lev,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow]
  ring

end OggCES.J0.DyadicCharacter

