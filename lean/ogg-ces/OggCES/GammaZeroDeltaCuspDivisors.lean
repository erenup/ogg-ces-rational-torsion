import OggCES.GammaZeroSignedCuspidalClasses
import OggCES.GammaZeroDivisorSignSums
import RationalModularFunctions
import Theorems.Thm_ModularCurve_ord_coeffEmb_modularUnitSeries_eq_zero_of_not_isCusp
import Theorems.Thm_ModularCurve_ord_coeffEmb_modularUnitSeries_eq_sub_of_ord_jqModC_neg
import Theorems.Thm_ModularCurve_modularUnitSeries_mem_modularFunctionField_all

/-! # The boundary divisors of the rational units Δ(z)/Δ(dz) on X₀(N) -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "F₀" => modularFunctionFieldFull N
local notation "j" => CharPModel.jBar N

/-- For every divisor d of the level, the difference of the cusp orders of
j(dz) and j(z) is represented by the principal divisor of the discriminant ratio. -/
theorem exists_delta_divisor (d : N.divisors) :
    ∃ D : Cuspidal.rationalDivisors N, rationalDivisorClass N D = 0 ∧
      ∀ v : Place C E, v.ord j < 0 →
        D.val.val v = v.ord (geometricCoordinate N (divisorDvd N d)) - v.ord j := by
  let : NeZero (d : ℕ) := ⟨(Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'⟩
  have mem : modularUnitSeries d ∈ F₀ := full_degeneracy_le (divisorDvd N d)
    (modularFunctionField_le_full d (modularUnitSeries_mem_modularFunctionField_all d))
  let u : F₀ := ⟨modularUnitSeries d, mem⟩
  let f := rationalFunctionHom F₀ u
  have un : u ≠ 0 := fun h => modularUnitSeries_ne_zero d (congrArg Subtype.val h)
  have nz : f ≠ 0 := (map_ne_zero _).mpr un
  let := isCurveOver_modularFunctionFieldBar N
  obtain ⟨D, principal, degree⟩ := HasPrincipalDivisors.exists_divisor (K := C) f nz
  let D₀ : Divisor.degZero (K := C) (F := E) := ⟨D, degree⟩
  have supported : D₀ ∈ Cuspidal.rationalDivisors N := by
    constructor
    · intro v reg
      exact (principal v).trans (ord_coeffEmb_modularUnitSeries_eq_zero_of_not_isCusp N d (divisorDvd N d) mem v
        (fun cusp => (not_lt_of_ge reg) ((isCusp_iff_ord_neg j v).mp cusp)))
    · intro σ
      let g := arithmeticGalois F₀ σ
      have fixed : g • f = f := (mem_range_rationalFunctionHom_iff _ _).mp ⟨u, rfl⟩ σ
      apply Finsupp.ext
      intro v
      change (g • D) v = D v
      rw [SemilinearAut.divisor_smul_apply, principal, principal]
      have ord := SemilinearAut.ord_smul g (g⁻¹ • v) f
      rwa [smul_inv_smul, fixed, eq_comm] at ord
  refine ⟨⟨D₀, supported⟩, Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr ⟨f, nz, principal⟩), ?_⟩
  intro v pole
  exact (principal v).trans (ord_coeffEmb_modularUnitSeries_eq_sub_of_ord_jqModC_neg N v pole d (divisorDvd N d) mem)

end OggCES.J0.AtkinLehnerSigns

