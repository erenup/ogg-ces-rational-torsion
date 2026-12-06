import OggCES.CubicEtaNineRational
import OggCES.ActualIntegralUnitComparison

/-! # The mod-two Euler pattern of the rational level-nine unit -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function UpperHalfPlane ModularForm CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor PadicDisc
  TernaryUnits CubicDescent
open scoped MatrixGroups Topology

/-- The normalized Euler exponents of an already represented rational eta
product can be read in every residual characteristic from the same product. -/
theorem eta_pattern_of_rational_representative (p : ℕ) [Fact p.Prime] {N : ℕ} (np : 0<N)
    (r : ℕ → ℤ) (b : ℤ) (ord : ∑ d ∈ N.divisors, (d:ℤ)*r d=24*b) (f : Functions N)
    (rep : RationalUnit.RepresentsUnit f (etaProduct N r))
    (inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ, etaProduct N r (g • z)=etaProduct N r z)
    (n : ℕ) (hn : 0<n) : rationalFourierPattern p N f n = (etaExponent N r n : ZMod p) := by
  obtain ⟨u,h1,exp⟩ := normalizedEtaProduct_qExpansion_integral N r b ord
  have vals (z : ℍ) : normalizedEtaProduct N r b z = etaUnitAtZero N r (Periodic.qParam 1 z) := by
    rw [normalizedEtaProduct,etaProduct_eq_leading_mul_unit N r b ord]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero _ (Periodic.qParam_ne_zero _))
  have hol := (analyticAt_etaUnitAtZero N r).congr (normalizedEtaProduct_germ_of_values N r b vals).symm
  have per : Periodic ((etaProduct N r) ∘ ofComplex) (1:ℝ) := by
    simpa [gammaZeroCuspWidth,np.ne'] using RationalUnit.cuspPeriod np inv 1
  let A := RationalUnit.comparison p np
  exact (A.integral_expansion _ _ ⟨rep,per⟩ b u h1 hol exp n hn).trans
    (padic_pattern_of_eta_qExpansion p u.val exp vals n hn)

/-- At every multiple of nine the unit (η(z)/η(9z))³ has dyadic pattern
one off the multiples of nine and zero on them. -/
theorem etaNine_dyadic_pattern {N : ℕ} (np : 0<N) (nine : 9∣N) (n : ℕ) :
    rationalFourierPattern 2 N (rationalEtaNine np nine) n = if 9∣n then 0 else 1 := by
  cases n with
  | zero => simp; rfl
  | succ n =>
    let r := fun d ↦ 3*pair 1 9 d
    have first := Nat.mem_divisors.mpr ⟨one_dvd N,np.ne'⟩
    have ninth := Nat.mem_divisors.mpr ⟨nine,np.ne'⟩
    have value : etaProduct N r = etaNine := by
      funext z
      rw [show etaProduct N r z = _ from pair_product first ninth 3 z]
      simp [etaNine]
    have rep : RationalUnit.RepresentsUnit (rationalEtaNine np nine) (etaProduct N r) :=
      value.symm ▸ (rationalEtaNine_spec np nine).1
    have inv (g : SL(2,ℤ)) (hg : g ∈ Gamma0 N) (z : ℍ) : etaProduct N r (g • z)=etaProduct N r z := by
      have h9 : g ∈ Gamma0 9 := GoodHecke.lower_iff.mpr ((Int.natCast_dvd_natCast.mpr nine).trans (GoodHecke.lower_iff.mp hg))
      rw [value]
      exact etaNine_invariant g h9 z
    have ord : (∑ d ∈ N.divisors, (d:ℤ)*r d)=24*(-1) := by
      rw [show (∑ d ∈ N.divisors, (d:ℤ)*r d)=_ from weighted_pair first ninth (fun d ↦ (d:ℤ)) 3]
      norm_num
    rw [eta_pattern_of_rational_representative 2 np r (-1) ord _ rep inv (n+1) (Nat.succ_pos _),
      show etaExponent N r (n+1) = _ from pair_euler first ninth 3 (n+1)]
    by_cases dv : 9∣n+1 <;> simp [dv,show (3:ZMod 2)=1 by decide]

end OggCES.J0.DyadicCharacter

