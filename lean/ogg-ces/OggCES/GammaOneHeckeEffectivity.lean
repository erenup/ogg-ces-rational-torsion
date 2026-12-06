import OggCES.GammaOneGeometricHeckeNorm

/-! # Positivity of the geometric Hecke correspondence -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "α" => heckeAlphaOneBar C N r
local notation "β" => heckeBetaOneBar C N r

/-- Pullback and pushforward give nonnegative coefficients at all places, including ramified ones. -/
theorem onGeometricDivisors_nonneg (D : Divisor C E) (eff : ∀ v, 0 ≤ D v) (v : GeometricPlace N) :
    0 ≤ onGeometricDivisors N r D v := by
  classical
  have h : HeckeInputsOneAlong C N r := (heckeDiamondInputsAll N).1 ⟨r,Fact.out⟩
  have ha : (heckeAlphaOneBar C N r).toRingHom.IsIntegral := h.2.1
  have hb : (heckeBetaOneBar C N r).toRingHom.IsIntegral := h.2.2.1
  let : HasPrincipalDivisors C ↥(mixedField N r) := h.2.2.2.1
  let B := Divisor.pullbackAlong β hb D
  have effB (w : Place C (mixedField N r)) : 0 ≤ B w := by
    change 0 ≤ Divisor.pullbackAlong β hb D w
    rw [Divisor.pullbackAlong_apply]
    exact mul_nonneg (Int.natCast_nonneg _) (eff _)
  let := algebraAlong α
  let := isScalarTower_along α
  let := isIntegral_along α ha
  change 0 ≤ Divisor.pushforward (↥E) B v
  rw [Divisor.pushforward_apply]
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact mul_nonneg (effB w) (Int.natCast_nonneg _)
  · exact le_rfl

/-- Over the geometric constant field an effective divisor of degree zero vanishes. -/
theorem geometric_effective_degree_zero (D : Divisor C E) (eff : ∀ v, 0 ≤ D v)
    (zero : Divisor.degree D = 0) : D = 0 := by
  classical
  have sum : ∑ v ∈ D.support, D v = Divisor.degree D := by
    calc
      _ = ∑ v ∈ D.support, Divisor.degree (Finsupp.single v (D v) : Divisor C E) := by
        simp only [Divisor.degree_single,geometric_place_degree,Nat.cast_one,mul_one]
      _ = _ := by
        rw [← map_sum]
        exact congrArg Divisor.degree (Finsupp.sum_single D)
  have van := (Finset.sum_eq_zero_iff_of_nonneg (fun v (_ : v ∈ D.support) ↦ eff v)).mp (sum.trans zero)
  ext v
  by_cases hv : v ∈ D.support
  · exact van v hv
  · exact Finsupp.notMem_support_iff.mp hv

end OggCES.J1.GoodHecke

