import OggCES.ModularFourierVerticalCongruence

/-! # The vertical Fourier congruence for every rational function of divisor twice a divisor -/

noncomputable section
open AlgebraicCurve IsLocalRing
open OggCES.J0 OggCES.J0.RationalFourier OggCES.J0.DyadicFourier
namespace ModularCurve
variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N

set_option backward.isDefEq.respectTransparency.types false in
/-- If the half-divisor class reduces to zero at a place above two, a rational
square twist of the prescribed function is congruent to one in the Fourier
valuation ring. This includes a principal half-divisor. -/
theorem jZero_fourier_congruence_of_even_divisor (odd : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2]
    (D : Divisor.degZero (K := Qbar) (F := ↥Fbar)) (red : reductionModL A N (Pic0.mk D) = 0)
    (κ : F₀ˣ) (ordκ : ∀ v : Place Qbar Fbar, v.ord (rationalFunctionHom F₀ κ.val) = 2 * D.val v) :
    ∃ (a : ℚˣ) (h : F₀ˣ) (w : localRing), IsUnit (1+4*w) ∧
      fourierFraction N 2 (algebraMap ℚ F₀ a.val * κ.val / h.val^2) =
        1+4*algebraMap localRing (Weierstrass.Frac 2) w := by
  obtain ⟨E, invariant, half, killed⟩ :=
    exists_fixed_half_divisor_of_even_orders N κ (fun w ↦ ⟨_,ordκ w⟩)
  have same : E = D := by
    apply Subtype.ext
    ext v
    have e := half v
    have d := ordκ v
    omega
  subst E
  by_cases zero : Pic0.mk D = 0
  · have principal : Pic0.mk D = Pic0.mk (0 : Divisor.degZero (K := Qbar) (F := ↥Fbar)) := zero
    obtain ⟨c,t,_,factor⟩ := rational_twist_of_equivalent_geometric_divisors N D 0 invariant
      (by intro σ; exact smul_zero _) principal 2 κ 1 ordκ (by intro v; simp)
    refine ⟨c⁻¹,t,0,by simp,?_⟩
    have cn : algebraMap ℚ F₀ c.val ≠ 0 := (map_ne_zero _).mpr c.ne_zero
    have tn : t.val ≠ 0 := t.ne_zero
    have cancel : algebraMap ℚ F₀ (c⁻¹).val * κ.val / t.val^2 = 1 := by
      rw [factor,Units.val_inv_eq_inv_val,map_inv₀]
      simp only [Units.val_one,one_mul]
      field_simp
    rw [cancel,map_one]
    simp
  · have fixed (σ : Gal(Qbar/ℚ)) : σ • Pic0.mk D = Pic0.mk D := by
      rw [galois_smul_pic0_def, SemilinearAut.pic0_smul_mk]
      exact congrArg Pic0.mk (Subtype.ext (invariant σ))
    exact jZero_fourier_vertical_congruence N odd A hA D zero fixed
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,killed⟩) red κ ordκ

end ModularCurve
