import OggCES.GammaOneYangEulerFactors
import OggCES.JFourierBridge
import OggCES.CongruenceFourierField

/-! # The width-one integral Laurent expansion of an unpowered Yang product -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J0 OggCES.J1 UpperHalfPlane Function Filter PowerSeries CongruenceFourier
open scoped Topology

/-- Euler exponents, indexed by k for the factor (1-q^{k+1}). -/
def exponents (N : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  ∑ g ∈ indices N, m g • residueExponent N g

/-- The unit factor in the Laurent expansion, as a function of the cusp parameter. -/
def productUnit (N : ℕ) (m : ℕ → ℤ) : ℂ → ℂ :=
  ∏ g ∈ indices N, (factorUnit N g)^(m g)

/-- The analytic germ of the product, with its exact integral Taylor series. -/
theorem productUnit_germ (N : ℕ) (m : ℕ → ℤ) :
    AnalyticAt ℂ (productUnit N m) 0 ∧ productUnit N m 0 = 1 ∧
      taylorAtZero (productUnit N m) =
        map (Int.castRingHom ℂ) (EulerRoot.product (exponents N m)) := by
  apply signed_euler_product_germ
  intro g _
  let c := map (Int.castRingHom ℂ) (EulerRoot.product (residueExponent N g))
  have sums (q : ℂ) (hq : ‖q‖ < 1) : HasSum (fun k : ℕ ↦ c.coeff k*q^k) (factorUnit N g q) := by
    simpa only [c,coeff_map,Int.coe_castRingHom] using factorUnit_hasSum N g hq
  refine ⟨(JFourier.hasFPowerSeriesOnBall_of_disk_sum sums).hasFPowerSeriesAt.analyticAt,?_,
    JFourier.taylorAtZero_eq_of_disk_sum sums⟩
  have atZero := (sums 0 (by simp)).tsum_eq
  simpa [c,zero_pow_eq,tsum_ite_eq,coeff_zero_eq_constantCoeff_apply] using atZero.symm

/-- Values on the entire upper half-plane, in the width-one coordinate. -/
theorem product_values {N : ℕ} (hn : 0 < N) (odd : Odd N) (m : ℕ → ℤ)
    (lattice : YangLattice N m) (z : ℍ) :
    product N hn m z = (Periodic.qParam 1 z)^(infinityOrder N m) *
      productUnit N m (Periodic.qParam 1 z) := by
  have eqn (g : ℕ) (h : g ∈ indices N) : factor N hn g z =
      leadingTerm N g z * factorUnit N g (Periodic.qParam 1 z) := by
    have limits := Finset.mem_Icc.mp (show g ∈ Finset.Icc 1 ((N-1)/2) from h)
    exact factor_eq_leading_mul_unit hn (by omega) (by omega) z
  simp only [product,productUnit,Finset.prod_apply,Pi.pow_apply,← prod_leadingTerm odd m lattice z,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun g hg ↦ by rw [eqn g hg,mul_zpow]

/-- The Laurent fraction of the computed integral series represents the actual product. -/
theorem product_represents {N : ℕ} (hn : 0 < N) (odd : Odd N) (m : ℕ → ℤ) (lattice : YangLattice N m) :
    Represents 1 (product N hn m)
      (laurent (infinityOrder N m) 1 (map (Int.castRingHom ℂ) (EulerRoot.product (exponents N m)))) := by
  obtain ⟨hol,one,taylor⟩ := productUnit_germ N m
  refine ⟨fun q : ℂ ↦ q^(infinityOrder N m)*productUnit N m q,productUnit N m,infinityOrder N m,1,
    (fun z ↦ by simpa only [Nat.cast_one] using product_values hn odd m lattice z),hol,one,.of_forall (fun _ ↦ by simp),fun k ↦ ?_,by rw [taylor]⟩
  rw [one_mul,taylor,coeff_map]
  exact isAlgebraic_intCast _

/-- Reduction of the integral leading-unit series gives the prescribed Euler exponents
at every positive index, for every prime, including 2 and 3. -/
theorem product_pattern_succ (N ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ → ℤ) (k : ℕ) :
    EulerRoot.pattern ℓ (map (Int.castRingHom ℤ_[ℓ]) (EulerRoot.product (exponents N m))) (k+1) =
      (exponents N m k : ZMod ℓ) := by
  simp [EulerRoot.map_int_product,EulerRoot.pattern,EulerRoot.exponents_product]

end OggCES.J1.Yang
