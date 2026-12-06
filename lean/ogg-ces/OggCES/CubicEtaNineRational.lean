import OggCES.CubicEtaNineInvariance

/-! # The rational modular unit t₉ and its cubic Euler pattern -/

noncomputable section
namespace OggCES.J0.CubicDescent
open ModularForm UpperHalfPlane Function TernaryUnits Matrix CongruenceSubgroup IntegralFourier
  FourierDivisor PadicDisc
open scoped MatrixGroups Manifold

private theorem etaNine_at_level {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) (w : ℤ) (z : ℍ) :
    etaProduct N (fun d ↦ w*pair 1 9 d) z = (eta (z : ℂ)/eta (9*(z : ℂ)))^w := by
  rw [pair_product (Nat.mem_divisors.mpr ⟨one_dvd N, pos.ne'⟩) (Nat.mem_divisors.mpr ⟨nine, pos.ne'⟩)]
  simp

/-- At every positive level divisible by nine, the analytic eta quotient t₉ is
represented by a rational modular unit, and its entire cubic Euler pattern vanishes. -/
theorem exists_etaNine_unit {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) :
    ∃ t : Functions N, RationalUnit.RepresentsUnit t etaNine ∧
      openDivisor pos.ne' t = 0 ∧ rationalFourierPattern 3 N t = 0 := by
  let r := fun d ↦ 3*pair 1 9 d
  let H := etaProduct N r
  have first : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N, pos.ne'⟩
  have ninth : 9 ∈ N.divisors := Nat.mem_divisors.mpr ⟨nine, pos.ne'⟩
  have eqH : H = etaNine := by funext z; exact (etaNine_at_level pos nine 3 z).trans (by simp [etaNine])
  have inv (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N) (z : ℍ) : H (g • z) = H z := by
    have h9 : g ∈ Gamma0 9 := GoodHecke.lower_iff.mpr
      ((Int.natCast_dvd_natCast.mpr nine).trans (GoodHecke.lower_iff.mp hg))
    simpa only [eqH] using etaNine_invariant g h9 z
  have eighth : H^8 = etaProduct N (fun d ↦ 24*pair 1 9 d) := by
    funext z
    rw [Pi.pow_apply, eqH, etaNine_at_level pos nine]
    simp [etaNine, ← pow_mul]
  have cusps (g : SL(2, ℤ)) : MeromorphicAt (cuspGerm N H g) 0 := by
    apply cusp_of_power pos (by decide : 0 < 8) (etaProduct_holomorphic N r) inv g
    rw [eighth]
    exact (etaProduct_order_at_gammaZero_cusp N pos g _ (pair_sum first ninth)).1
  have ord : (∑ d ∈ N.divisors, (d : ℤ)*r d) = 24*(-1) := by
    change (∑ d ∈ N.divisors, (d : ℤ)*(3*pair 1 9 d)) = _
    rw [weighted_pair first ninth (fun d ↦ (d : ℤ)) 3]
    norm_num
  obtain ⟨u, h1, expansion⟩ := normalizedEtaProduct_qExpansion_integral N r (-1) ord
  have values (z : ℍ) : normalizedEtaProduct N r (-1) z = etaUnitAtZero N r (Periodic.qParam 1 z) := by
    rw [normalizedEtaProduct, etaProduct_eq_leading_mul_unit N r (-1) ord]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero (-1) (Periodic.qParam_ne_zero _))
  have hol := (analyticAt_etaUnitAtZero N r).congr (normalizedEtaProduct_germ_of_values N r (-1) values).symm
  let A := RationalUnit.comparison 3 pos
  obtain ⟨t, rep⟩ := A.rationalLift H (-1) u (etaProduct_holomorphic N r) (etaProduct_ne_zero N r)
    inv cusps h1 hol expansion
  refine ⟨t, eqH ▸ rep.1, A.open_divisor _ _ rep (etaProduct_holomorphic N r) (etaProduct_ne_zero N r), ?_⟩
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    have p := (A.integral_expansion _ _ rep (-1) u h1 hol expansion (n+1) (Nat.succ_pos n)).trans
      (padic_pattern_of_eta_qExpansion 3 u.val expansion values (n+1) (Nat.succ_pos n))
    change rationalFourierPattern 3 N t (n+1) = (etaExponent N (fun d ↦ 3*pair 1 9 d) (n+1) : ZMod 3) at p
    rw [pair_euler first ninth] at p
    change rationalFourierPattern 3 N t (n+1) = (0 : ZMod 3)
    simpa only [Int.cast_mul, Int.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul] using p

/-- The rational unit on X₀(N) whose analytic representative is (η(z)/η(9z))³. -/
def rationalEtaNine {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) : Functions N :=
  (exists_etaNine_unit pos nine).choose

theorem rationalEtaNine_spec {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) :
    RationalUnit.RepresentsUnit (rationalEtaNine pos nine) etaNine ∧
      openDivisor pos.ne' (rationalEtaNine pos nine) = 0 ∧
      rationalFourierPattern 3 N (rationalEtaNine pos nine) = 0 :=
  (exists_etaNine_unit pos nine).choose_spec

end OggCES.J0.CubicDescent

