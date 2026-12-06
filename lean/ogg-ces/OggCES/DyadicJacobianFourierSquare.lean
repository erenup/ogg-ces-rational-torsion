import OggCES.DyadicFourierCongruence
import OggCES.FourierPatternSquareTwist
import OggCES.DyadicPreparedUnitSquare
import OggCES.DyadicHecke

/-! # The dyadic normalized unit of a rational function with a specializing half-divisor -/

noncomputable section
open AlgebraicCurve IsLocalRing
open OggCES.J0 OggCES.J0.RationalFourier
namespace ModularCurve
variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- At an odd level, if div κ = 2D and [D] reduces to zero at two,
the normalized unit of the actual Fourier expansion of κ is a square. -/
theorem jZero_dyadic_fourier_unit_square (odd : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar)) (red : reductionModL A N (Pic0.mk D) = 0)
    (κ : F₀ˣ) (ordκ : ∀ v : Place Qbar Fbar, v.ord (ι κ.val) = 2 * D.val v) :
    let z := Units.map (fourierFraction N 2).toMonoidHom κ
    (∃ U : Weierstrass.Series 2, PowerSeries.constantCoeff U = 1 ∧ U^2 = (Weierstrass.unitPart z).val) ∧
      rationalPattern N 2 (.ofMul κ) = 0 := by
  intro z
  obtain ⟨a,h,w,_,congruent⟩ := jZero_fourier_congruence_of_even_divisor N odd A hA D red κ ordκ
  let t := Units.map (algebraMap ℚ F₀).toMonoidHom a * κ / h^2
  let y := Units.map (fourierFraction N 2).toMonoidHom t
  have even := even_geometric_orders_of_square_twist N a κ h (fun v ↦ ⟨D.val v,ordκ v⟩)
  obtain ⟨pair⟩ := radical_pair_of_geometric_orders N 2 (n:=2) (by decide) t even
  have value : y.val = 1+4*algebraMap DyadicFourier.localRing (Weierstrass.Frac 2) w := by
    change fourierFraction N 2 t.val = _
    dsimp only [t]
    rw [Units.val_div_eq_div_val,Units.val_mul,Units.val_pow_eq_pow_val]
    exact congruent
  have pat : rationalPattern N 2 (.ofMul t) = 0 :=
    (DyadicFourier.unit_square_of_radical_pair_and_congruence y pair w value).2
  have zero := (dyadicPattern_square_twist N a κ h).symm.trans pat
  exact ⟨(EulerRoot.padic_root_iff_pattern_zero 2 _ (Weierstrass.constant_unitPart z)).mpr zero,zero⟩

/-- Eichler–Shimura supplies the vanishing specialization when the
half-divisor represents the Hecke difference of a rational point. -/
theorem jZero_hecke_difference_fourier_square (odd : ¬ 2 ∣ N) (x : JZero N)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x)
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (rep : Pic0.mk D = heckeOperatorBar N ⟨2,Nat.prime_two⟩ x - 3 • x)
    (κ : F₀ˣ) (ordκ : ∀ v : Place Qbar Fbar, v.ord (ι κ.val) = 2 * D.val v) :
    let z := Units.map (fourierFraction N 2).toMonoidHom κ
    (∃ U : Weierstrass.Series 2, PowerSeries.constantCoeff U = 1 ∧ U^2 = (Weierstrass.unitPart z).val) ∧
      rationalPattern N 2 (.ofMul κ) = 0 := by
  obtain ⟨A,σ,hA,hσ⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨2,Nat.prime_two⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def Nat.prime_two hA
  apply jZero_dyadic_fourier_unit_square N odd A hA D _ κ ordκ
  rw [rep]
  exact reduction_hecke_difference_of_fixed N 2 odd A hA σ hσ x (fixed σ)

end ModularCurve
