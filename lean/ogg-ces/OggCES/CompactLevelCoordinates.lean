import OggCES.CompactLevelOneGeometry
import OggCES.LargePrimeInduction

/-! The level-one coordinates of the inductive divisor argument on the
actual normalized affine j-chart. -/

section
noncomputable section
namespace OggCES.J0.CompactLevelOne
open AlgebraicGeometry GlobalTate NormalizedCharts CompactWeil CompactChart
  FourierGalois IsDedekindDomain Polynomial UniqueFactorizationMonoid LargePrime
open scoped Polynomial
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

local notation "h₁" => (one_ne_zero : (1 : ℕ) ≠ 0)
local notation "ν" => FourierDivisor.openDivisor h₁
local notation "E" => field ℚ 1 h₁

private theorem open_kernel (u : IntegralFourier.Functions 1) :
    ν u = 0 ↔ ∃ c : ℚ, u.toMul.val = (c : IntegralFourier.jField 1) := by
  let g := Units.map (FourierDivisor.functionHom h₁).toMonoidHom u.toMul
  let d := fourierPrincipal ℚ 1 h₁ (Additive.ofMul g)
  have equiv : restrict ℚ 1 h₁ d = ν u := by
    ext v
    exact fourierPrincipal_finite ℚ 1 h₁ g v
  have zero : degree (modelToConstants ℚ 1 h₁) d = 0 :=
    principal_divisor_degree_zero ℚ 1 h₁ _
  constructor
  · intro h
    have bd : d ∈ boundary ℚ 1 h₁ := equiv.trans h
    have eqn := boundary_eq_single ℚ d bd
    have h' := congrArg (degree (modelToConstants ℚ 1 h₁)) eqn
    rw [degree_section,zero] at h'
    rw [← h',map_zero] at eqn
    obtain ⟨c,hc⟩ := (fourierPrincipal_kernel ℚ 1 h₁ g).mp eqn
    refine ⟨c,(FourierDivisor.functionHom h₁).injective ?_⟩
    rw [map_ratCast]
    exact hc.trans (eq_ratCast _ _)
  · rintro ⟨c,hc⟩
    apply equiv.symm.trans
    suffices hz : d = 0 by rw [hz,map_zero]
    apply (fourierPrincipal_kernel ℚ 1 h₁ g).mpr
    refine ⟨c,?_⟩
    change FourierDivisor.functionHom h₁ u.toMul.val = _
    rw [hc,map_ratCast,eq_ratCast]


private theorem standard_kernel (u : Additive (RatFunc ℚ)ˣ) :
    OggCES.LevelOne.affineDivisor ℚ u = 0 ↔ ∃ c : ℚ, u.toMul.val = (c : RatFunc ℚ) := by
  let f := u.toMul.val
  constructor
  · intro h
    have counts : normalizedFactors f.num = normalizedFactors f.denom := by
      apply Multiset.ext.mpr
      intro p
      by_cases mem : p ∈ normalizedFactors f.num ∨ p ∈ normalizedFactors f.denom
      · have pp : p.Monic ∧ Irreducible p := by
          rcases mem with hm | hm
          · have v := (Polynomial.mem_normalizedFactors_iff (RatFunc.num_ne_zero u.toMul.ne_zero)).mp hm
            exact ⟨v.2.1,v.1⟩
          · have v := (Polynomial.mem_normalizedFactors_iff f.denom_ne_zero).mp hm
            exact ⟨v.2.1,v.1⟩
        have hp := DFunLike.congr_fun h (⟨p,pp⟩ : OggCES.LevelOne.FinitePoint ℚ)
        change ((normalizedFactors f.num).count p : ℤ) - (normalizedFactors f.denom).count p = 0 at hp
        exact_mod_cast sub_eq_zero.mp hp
      · push Not at mem
        rw [Multiset.count_eq_zero_of_notMem mem.1,Multiset.count_eq_zero_of_notMem mem.2]
    have eqn : f.num = C f.num.leadingCoeff * f.denom := by
      calc
        f.num = C f.num.leadingCoeff * (normalizedFactors f.num).prod :=
          (leadingCoeff_mul_prod_normalizedFactors f.num).symm
        _ = _ := by
          rw [counts]
          have hd := leadingCoeff_mul_prod_normalizedFactors f.denom
          simpa [f.monic_denom.leadingCoeff] using congrArg (C f.num.leadingCoeff * ·) hd
    refine ⟨f.num.leadingCoeff,?_⟩
    calc
      f = _ := f.num_div_denom.symm
      _ = _ := by nth_rw 1 [eqn]; rw [map_mul,mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero),
                    RatFunc.algebraMap_C,eq_ratCast]
  · rintro ⟨c,hc⟩
    have nc : c ≠ 0 := fun z ↦ u.toMul.ne_zero (by rw [hc,z,Rat.cast_zero])
    ext p
    change OggCES.LevelOne.finiteOrder u.toMul.val p.val = 0
    rw [hc,← eq_ratCast (RatFunc.C : ℚ →+* RatFunc ℚ) c]
    unfold OggCES.LevelOne.finiteOrder
    rw [RatFunc.num_C,RatFunc.denom_C,normalizedFactors_one,
      normalizedFactors_of_isUnit ((Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr nc))]
    simp

theorem kernel_eq : (ν).ker = jLineDivisor.ker := by
  ext f
  change ν f = 0 ↔ OggCES.LevelOne.affineDivisor ℚ _ = 0
  rw [open_kernel,standard_kernel]
  change (∃ c : ℚ, f.toMul.val = _) ↔ ∃ c : ℚ, IntegralFourier.levelOneEquiv.symm f.toMul.val = _
  constructor
  · rintro ⟨c,eq⟩
    exact ⟨c,by rw [eq,map_ratCast]⟩
  · rintro ⟨c,eq⟩
    exact ⟨c,IntegralFourier.levelOneEquiv.symm.injective (by rw [map_ratCast]; exact eq)⟩

theorem jLine_surjective : Function.Surjective jLineDivisor :=
  OggCES.LevelOne.affineDivisor_surjective.comp (Units.mapEquiv IntegralFourier.levelOneEquiv.symm.toMulEquiv).toAdditive.surjective

/-- The original level-one coordinate on the true affine-ring divisors. -/
def actualLevelOne : LevelOneCoordinate ν where
  functions := (Units.mapEquiv IntegralFourier.levelOneEquiv.symm.toMulEquiv).toAdditive
  divisors := (QuotientAddGroup.quotientKerEquivOfSurjective ν fourier_divisor_surjective).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq kernel_eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective jLineDivisor jLine_surjective))
  map_divisor f := by
    change _ = jLineDivisor f
    have eqn := (QuotientAddGroup.quotientKerEquivOfSurjective ν fourier_divisor_surjective).symm_apply_apply
      (QuotientAddGroup.mk' (ν).ker f)
    exact congrArg ((QuotientAddGroup.quotientAddEquivOfEq kernel_eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective jLineDivisor jLine_surjective)) eqn

/-- The finite closed points of the actual positive-level normalizations. -/
def finitePlaces : ℕ → Type
  | 0 => PEmpty
  | n+1 => HeightOneSpectrum (affineRing ℚ (n+1) (Nat.succ_ne_zero n))

abbrev divisorGroup (n : ℕ) := finitePlaces n →₀ ℤ

def arithmeticDivisor : ∀ n, IntegralFourier.Functions n →+ divisorGroup n
  | 0 => 0
  | n+1 => FourierDivisor.openDivisor (Nat.succ_ne_zero n)

/-- The complete coordinate base of the level induction, including its
level-one entry, on all positive-level normalized j charts. -/
def levelCoordinates : LevelCoordinates IntegralFourier.Functions divisorGroup :=
  LevelCoordinates.ofJFields arithmeticDivisor actualLevelOne.divisors
    (AddMonoidHom.ext actualLevelOne.map_divisor)

end OggCES.J0.CompactLevelOne
