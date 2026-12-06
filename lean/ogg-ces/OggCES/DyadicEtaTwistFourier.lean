import OggCES.EtaEulerCoordinates
import OggCES.CubicMultiplierGenerators
import OggCES.CDTCommonCusp

/-! # The integral width-eight expansion of cubed eta products

The ordinary Euler product still uses the parameter q. Only its leading
power requires the parameter Q with Q^8 = q. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter PowerSeries UpperHalfPlane ModularForm CongruenceFourier IntegralFourier
open scoped Topology

def etaTwist (N : ℕ) (c : ℕ → ℤ) : ℍ → ℂ := etaProduct N (fun d ↦ 3*c d)

def twistOrder (N : ℕ) (c : ℕ → ℤ) : ℤ := ∑ d ∈ N.divisors, (d : ℤ)*c d

/-- The unit-leading integral series in q, before q is replaced by Q^8. -/
def twistSeries (N : ℕ) (c : ℕ → ℤ) : PowerSeries ℤ :=
  EulerRoot.product (fun i ↦ etaExponent N (fun d ↦ 3*c d) (i+1))

def twistFraction (N : ℕ) (c : ℕ → ℤ) : K :=
  (algebraMap _ K (X : PowerSeries ℤ))^(twistOrder N c) *
    algebraMap _ K (expand 8 (by decide) (twistSeries N c))

private theorem param_dilate (w : ℝ) (d : ℕ) (z : ℍ) :
    Periodic.qParam w ((d : ℂ)*z) = (Periodic.qParam w z)^d := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Pointwise factorization including the fractional leading order at infinity. -/
theorem etaTwist_values (N : ℕ) (c : ℕ → ℤ) (z : ℍ) :
    etaTwist N c z = (Periodic.qParam 8 z)^twistOrder N c *
      etaUnitAtZero N (fun d ↦ 3*c d) (Periodic.qParam 1 z) := by
  have q3 : Periodic.qParam 24 z ^ 3 = Periodic.qParam 8 z := by
    simpa using CDT.qParam_power_at_width (a:=8) (n:=3) (by decide) (by decide) z
  have term (d : ℕ) : eta ((d:ℂ)*z)^(3*c d) =
      Periodic.qParam 8 z ^ ((d : ℤ)*c d) *
      eulerUnit ((Periodic.qParam 1 z)^d)^(3*c d) := by
    simp only [eta, eta_q, param_dilate, mul_zpow, eulerUnit]
    congr 1
    rw [zpow_mul, zpow_mul, zpow_natCast]
    congr 1
    rw [← q3]
    norm_cast
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  simp only [etaTwist,etaProduct,term,Finset.prod_mul_distrib,etaUnitAtZero,twistOrder,
    zpow_sum_eq_prod _ _ _ (Periodic.qParam_ne_zero _)]

theorem etaTwist_represents (N : ℕ) (c : ℕ → ℤ) :
    Represents 8 (etaTwist N c) (specialize ℂ (twistFraction N c)) := by
  let R := etaUnitAtZero N (fun d ↦ 3*c d)
  let U := fun q : ℂ ↦ R (q^8)
  have r : AnalyticAt ℂ R 0 := analyticAt_etaUnitAtZero .. 
  have u : AnalyticAt ℂ U 0 :=
    (show AnalyticAt ℂ R ((fun q : ℂ ↦ q^8) 0) by simpa using r).comp (f := fun q : ℂ ↦ q^8) (analyticAt_id.pow 8)
  have taylor : taylorAtZero U = map (Int.castRingHom ℂ) (expand 8 (by decide) (twistSeries N c)) := by
    rw [show taylorAtZero U = expand 8 (by decide) (taylorAtZero R) from PadicDisc.taylor_at_power r (by decide),
      map_expand, taylor_etaUnitAtZero_eq_eulerProduct]
    rfl
  refine ⟨fun q ↦ q^(twistOrder N c)*U q,U,twistOrder N c,1,fun z ↦ ?_,u,by simp [U,R],
    .of_forall (fun _ ↦ by simp),fun n ↦ ?_,?_⟩
  · have q8 : Periodic.qParam 8 z^8 = Periodic.qParam 1 z := by
      simpa using CDT.qParam_power_at_width (a:=1) (n:=8) one_pos (by decide) z
    change etaTwist N c z = (Periodic.qParam 8 z)^twistOrder N c *
      etaUnitAtZero N (fun d ↦ 3*c d) ((Periodic.qParam 8 z)^8)
    rw [q8,etaTwist_values]
  · rw [one_mul,taylor,coeff_map]
    exact (isIntegral_intCast _).isAlgebraic
  · rw [taylor]
    simp [twistFraction,laurent]

/-- The binary Euler exponents of the actual normalized Fourier expansion.
Index zero follows the convention for patterns used by the project. -/
def twistPattern (N : ℕ) (c : ℕ → ℤ) : ℕ → ZMod 2 :=
  EulerRoot.pattern 2 (map (Int.castRingHom ℤ_[2]) (twistSeries N c))

theorem twistPattern_succ (N : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    twistPattern N c (n+1) = (etaExponent N c (n+1) : ZMod 2) := by
  simp only [twistPattern,twistSeries,EulerRoot.map_int_product,EulerRoot.pattern,EulerRoot.exponents_product]
  have three : PadicInt.toZMod (3 : ℤ_[2]) = (1 : ZMod 2) :=
    (map_ofNat PadicInt.toZMod 3).trans (by decide)
  simp [etaExponent,← Finset.mul_sum,three]

end OggCES.J0.DyadicCharacter

