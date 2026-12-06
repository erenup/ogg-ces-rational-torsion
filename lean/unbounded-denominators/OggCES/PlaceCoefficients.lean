module

public import OggCES.RootDenominators
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-! The rational prime below a finite place and the actual coefficient
embeddings of its p-adic integers and field into the completed number field. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.RootDenominators

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum UniformSpace
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

abbrev below := w.under ℤ
abbrev residuePrime : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv (below w)

instance residuePrime_fact : Fact (residuePrime w).val.Prime := ⟨(residuePrime w).property⟩

omit [NumberField K] in
theorem above : w.asIdeal.LiesOver (below w).asIdeal := Ideal.over_under _

/-- Extend the rational embedding by continuity for the two adic topologies. -/
def embedCompletion : (below w).adicCompletion ℚ →+* w.adicCompletion K :=
  letI := above w
  let f := algebraMap (WithVal ((below w).valuation ℚ)) (WithVal (w.valuation K))
  ((adicCompletion.equiv K w).symm.toRingHom).comp
    ((Completion.mapRingHom f (uniformContinuous_algebraMap_liesOver ℚ K (below w) w).continuous).comp
      (adicCompletion.equiv ℚ (below w)).toRingHom)

theorem continuous_embedCompletion : Continuous (embedCompletion w) :=
  (adicCompletion.continuous_ofCompletion K w).comp
    (Completion.continuous_map.comp (adicCompletion.continuous_toCompletion ℚ (below w)))

def placeField : ℚ_[residuePrime w] →+* w.adicCompletion K :=
  (embedCompletion w).comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (below w)).symm.toRingEquiv.toRingHom

theorem continuous_placeField : Continuous (placeField w) :=
  (continuous_embedCompletion w).comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (below w)).symm.continuous

/-- Every integral p-adic coefficient maps into the valuation ring at w. -/
theorem integral_placeField (x : ℤ_[residuePrime w]) :
    placeField w x ∈ w.adicCompletionIntegers K := by
  refine (PadicInt.denseRange_intCast (p := (residuePrime w).val)).induction_on (p := fun t : ℤ_[residuePrime w] ↦ placeField w t ∈ w.adicCompletionIntegers K) x ?_ ?_
  · apply (Valued.isClosed_integer (w.adicCompletion K)).preimage
    exact (continuous_placeField w).comp continuous_subtypeVal
  · intro z
    rw [PadicInt.coe_intCast,map_intCast]
    exact intCast_mem (w.adicCompletionIntegers K) z

def placeInteger : ℤ_[residuePrime w] →+* w.adicCompletionIntegers K :=
  ((placeField w).comp PadicInt.Coe.ringHom).codRestrict _ (integral_placeField w)

@[simp] theorem placeInteger_coe (z : ℤ_[residuePrime w]) :
    (placeInteger w z : w.adicCompletion K) = placeField w z := rfl

theorem placeInteger_injective : Function.Injective (placeInteger w) :=
  fun _ _ h ↦ Subtype.ext ((placeField w).injective (congrArg Subtype.val h))

end OggCES.J0.RootDenominators
