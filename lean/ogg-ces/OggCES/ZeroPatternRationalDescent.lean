import OggCES.GammaZeroKummerRigidity
import OggCES.OrbitRootNormalization
import OggCES.OrdinaryTowerRoot
import OggCES.CompactLevelCoordinates

/-! The zero-pattern branch of the level induction on the actual rational
Fourier field, with only the integer unbounded-denominators theorem as its
external mathematical input. -/

section
noncomputable section
namespace OggCES.J0.PadicDisc
open CongruenceFourier TraceCongruence WithZero

theorem rational_factor_of_zero_pattern_of_criteria {N ℓ : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hn : 0 < N) (large : 5 ≤ ℓ) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0) :
    ∃ b : IntegralFourier.jField N, ∃ c : ℚ, c ≠ 0 ∧
      x.val = algebraMap ℚ IntegralFourier.K c * b.val^ℓ := by
  obtain ⟨y,power⟩ := ordinary_tower_root_of_criteria crit hn x nx divisor zero
  have hp : ℓ.Prime := Fact.out
  have yn : y ≠ 0 := by
    intro ey
    have xp : (rationalFixedEmbedding N x).val = 0 := by rw [← power,ey,zero_pow hp.ne_zero]
    have xz := (rationalFixedEmbedding N).injective (show rationalFixedEmbedding N x = rationalFixedEmbedding N 0 from
      Subtype.ext (xp.trans (congrArg Subtype.val (map_zero (rationalFixedEmbedding N))).symm))
    exact nx (congrArg Subtype.val xz)
  exact rational_radical_up_to_scalar hn hp.pos y yn (rational_power_modular_root hn hp large y x power) x power.symm

theorem rational_factor_of_zero_pattern (cdt : IntegerCDT) {N ℓ : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (large : 5 ≤ ℓ) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0) :
    ∃ b : IntegralFourier.jField N, ∃ c : ℚ, c ≠ 0 ∧
      x.val = algebraMap ℚ IntegralFourier.K c * b.val^ℓ :=
  rational_factor_of_zero_pattern_of_criteria (.ofIntegerCDT ℓ cdt) hn large x nx divisor zero

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

theorem rational_constant_open_divisor {N : ℕ} (hn : 0 < N) (c : ℚˣ) :
    FourierDivisor.openDivisor (N := N) hn.ne'
      (Additive.ofMul (Units.map (algebraMap ℚ (IntegralFourier.jField N)).toMonoidHom c)) = 0 := by
  let R := GlobalTate.affineRing ℚ N hn.ne'
  let K := GlobalTate.field ℚ N hn.ne'
  let a := Units.map (algebraMap ℚ R).toMonoidHom c
  have base (b : ℚ) : algebraMap R K (algebraMap ℚ R b) = algebraMap ℚ K b :=
    RingHom.congr_fun (Subsingleton.elim ((algebraMap R K).comp (algebraMap ℚ R)) (algebraMap ℚ K)) b
  ext v
  change -log (v.valuation K (FourierDivisor.functionHom hn.ne' (algebraMap ℚ _ c.val))) = 0
  rw [show FourierDivisor.functionHom hn.ne' (algebraMap ℚ _ c.val) = algebraMap ℚ K c.val from
    RingHom.congr_fun (Subsingleton.elim ((FourierDivisor.functionHom hn.ne').comp (algebraMap ℚ _)) (algebraMap ℚ K)) c.val,← base]
  change -log (v.valuation K (algebraMap R K a.val)) = 0
  have le := v.valuation_le_one (K := K) a.val
  have le' := v.valuation_le_one (K := K) (a⁻¹).val
  have prod : v.valuation K (algebraMap R K a.val) * v.valuation K (algebraMap R K (a⁻¹).val) = 1 := by
    rw [← map_mul,← map_mul,Units.mul_inv,map_one,map_one]
  have ge : 1 ≤ v.valuation K (algebraMap R K a.val) := by
    calc
      1 = _ := prod.symm
      _ ≤ _ := mul_le_of_le_one_right' le'
  have eqn : v.valuation K (algebraMap R K a.val) = 1 := le_antisymm le ge
  rw [eqn]; simp

theorem splits_of_zero_pattern_of_criteria {N ℓ : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ) (hn : 0 < N)
    (large : 5 ≤ ℓ) (u : IntegralFourier.Functions N) (divisor : LargePrime.Allowed (FourierDivisor.openDivisor hn.ne') ℓ u)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ u.toMul.val (fun h ↦ u.toMul.ne_zero (Subtype.ext h)))) = 0) :
    LargePrime.Splits (FourierDivisor.openDivisor hn.ne') ℓ u := by
  have nx : u.toMul.val.val ≠ 0 := fun h ↦ u.toMul.ne_zero (Subtype.ext h)
  obtain ⟨b,c,nc,pow⟩ := rational_factor_of_zero_pattern_of_criteria crit hn large u.toMul.val nx
    ((FourierDivisor.openDivisor_multiple_iff hn.ne' u ℓ).mp divisor) zero
  have nb : b ≠ 0 := by
    intro h; subst b
    change u.toMul.val.val = _ * (0 : IntegralFourier.K)^ℓ at pow
    rw [zero_pow (Fact.out : ℓ.Prime).ne_zero,mul_zero] at pow
    exact nx pow
  let t := Units.mk0 c nc
  refine ⟨Additive.ofMul (Units.map (algebraMap ℚ (IntegralFourier.jField N)).toMonoidHom t),
    Additive.ofMul (Units.mk0 b nb),rational_constant_open_divisor hn t,?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  exact pow

theorem splits_of_zero_pattern (cdt : IntegerCDT) {N ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < N)
    (large : 5 ≤ ℓ) (u : IntegralFourier.Functions N) (divisor : LargePrime.Allowed (FourierDivisor.openDivisor hn.ne') ℓ u)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ u.toMul.val (fun h ↦ u.toMul.ne_zero (Subtype.ext h)))) = 0) :
    LargePrime.Splits (FourierDivisor.openDivisor hn.ne') ℓ u :=
  splits_of_zero_pattern_of_criteria (.ofIntegerCDT ℓ cdt) hn large u divisor zero

end OggCES.J0.PadicDisc
