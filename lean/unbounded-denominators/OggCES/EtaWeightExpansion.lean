module
public import OggCES.EtaEulerCoordinates
public import OggCES.ShiftedPairCDT

/-! A nowhere-zero weight factor with a normalized integral expansion at
each positive integral width, simultaneously for all positive and negative powers. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.EtaWeight
open Function Filter PowerSeries UpperHalfPlane ModularForm TraceCongruence
open scoped Topology MatrixGroups Manifold
def exponents (k : ℤ) (d : ℕ) : ℤ := if d = 1 then 4*k else -2*k

def factor (k : ℤ) := etaProduct 2 (exponents k)

theorem factor_value (k : ℤ) (z : ℍ) : factor k z =
    eta z ^ (4*k) * eta ((2:ℂ)*z) ^ (-2*k) := by
  simp [factor,etaProduct,show (2:ℕ).divisors = {1,2} by decide,exponents]

theorem factor_power (k : ℤ) : factor k = (factor 1)^k := by
  ext z
  change factor k z = factor 1 z ^ k
  simp only [factor_value,mul_one,mul_zpow,← zpow_mul]

theorem nonzero (k : ℤ) (z : ℍ) : factor k z ≠ 0 :=
  etaProduct_ne_zero 2 _ z

theorem holomorphic (k : ℤ) : MDiff (factor k) :=
  etaProduct_holomorphic 2 _

theorem leading (k : ℤ) : ∑ d ∈ (2:ℕ).divisors, (d:ℤ)*exponents k d = 24*0 := by
  simp [show (2:ℕ).divisors = {1,2} by decide,exponents]
  ring

theorem unit_value (k : ℤ) (z : ℍ) : factor k z = etaUnitAtZero 2 (exponents k) (Periodic.qParam 1 z) := by
  simpa [factor] using etaProduct_eq_leading_mul_unit 2 (exponents k) 0 (leading k) z

def integralSeries (k : ℤ) := EulerRoot.product (fun i ↦ etaExponent 2 (exponents k) (i+1))

theorem series_cancel (k : ℤ) : integralSeries (-k) * integralSeries k = 1 := by
  rw [integralSeries,integralSeries,← EulerRoot.product_add]
  convert EulerRoot.product_zero (R := ℤ) using 2
  funext i
  simp [etaExponent,exponents,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by split <;> ring

theorem expansion_one (k : ℤ) :
    Expansion 1 (fun n ↦ ((integralSeries k).coeff n : ℂ)) (factor k) := by
  let U := etaUnitAtZero 2 (exponents k)
  have p : Periodic (factor k ∘ ofComplex) (1:ℝ) := by
    apply UpperHalfPlane.periodic_comp_ofComplex
    intro z
    rw [unit_value,unit_value]
    congr 1
    simp only [Periodic.qParam,coe_vadd,Complex.ofReal_one,div_one,mul_add,mul_one,Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  have germ := normalizedEtaProduct_germ_of_values 2 (exponents k) 0 (by
    intro z; simpa [normalizedEtaProduct,factor] using unit_value k z)
  have eqn : cuspFunction 1 (factor k) =ᶠ[𝓝 0] U := by
    have zero : normalizedEtaProduct 2 (exponents k) 0 = factor k := by
      funext z; simp [normalizedEtaProduct,factor]
    rwa [zero] at germ
  have ex := PadicDisc.expansion_of_analytic_germ (w := 1) one_pos (holomorphic k) (by simpa using p)
    (analyticAt_etaUnitAtZero 2 (exponents k)) (by simpa using eqn.filter_mono nhdsWithin_le_nhds)
  simpa only [taylor_etaUnitAtZero_eq_eulerProduct,coeff_map,Int.coe_castRingHom,integralSeries] using ex

def atWidth (k : ℤ) (h : ℕ) (hh : 0 < h) : PowerSeries ℤ := expand h hh.ne' (integralSeries k)

theorem width_cancel (k : ℤ) (h : ℕ) (hh : 0 < h) : atWidth (-k) h hh * atWidth k h hh = 1 := by
  rw [atWidth,atWidth,← map_mul,series_cancel,map_one]

theorem expansion (k : ℤ) (h : ℕ) (hh : 0 < h) :
    Expansion h (fun n ↦ ((atWidth k h hh).coeff n : ℂ)) (factor k) := by
  intro z
  have eqn : Periodic.qParam h (z:ℂ)^h = Periodic.qParam 1 z := by
    simp only [Periodic.qParam,← Complex.exp_natCast_mul,Complex.ofReal_natCast,Complex.ofReal_one,div_one]
    congr 1
    have nz : (h:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp
  let b (m : ℕ) := ((atWidth k h hh).coeff m : ℂ) * Periodic.qParam h z ^ m
  change HasSum b _
  have inj : Injective (h*·) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left hh e
  apply (inj.hasSum_iff (fun m hm ↦ ?_)).mp
  · change HasSum (fun n ↦ ((expand h hh.ne' (integralSeries k)).coeff (h*n) : ℂ) * Periodic.qParam h z ^ (h*n)) _
    simpa only [coeff_expand_mul,pow_mul,eqn,Nat.cast_one] using expansion_one k z
  · dsimp only [b,atWidth]
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨n,e⟩ ↦ hm ⟨n,e.symm⟩),Int.cast_zero,zero_mul]
end OggCES.J0.EtaWeight
