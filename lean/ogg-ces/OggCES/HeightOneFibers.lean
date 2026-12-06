/-
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finite fibers of contraction on height-one primes

The prime factors of a single nonzero principal ideal bound the fiber
over a height-one prime under an injective map of Dedekind domains.
-/

namespace IsDedekindDomain.HeightOneSpectrum

/-- The fiber of contraction lies among the prime factors of the image of
any nonzero element of the contracted prime. -/
theorem finite_fiber_of_comap {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] (i : A →+* B) (inj : Function.Injective i)
    (f : HeightOneSpectrum B → HeightOneSpectrum A)
    (comap : ∀ w, (f w).asIdeal = w.asIdeal.comap i) (v : HeightOneSpectrum A) :
    (f ⁻¹' {v}).Finite := by
  obtain ⟨a, ha, ne⟩ := v.asIdeal.ne_bot_iff.mp v.ne_bot
  have nonzero : i a ≠ 0 := fun h ↦ ne (inj (h.trans (map_zero i).symm))
  have nonzeroIdeal : Ideal.span {i a} ≠ (⊥ : Ideal B) :=
    fun h ↦ nonzero (Ideal.span_singleton_eq_bot.mp h)
  apply (Ideal.finite_factors (I := Ideal.span {i a}) nonzeroIdeal).subset
  intro w hw
  have mem : a ∈ (f w).asIdeal := by
    rw [show f w = v from hw]
    exact ha
  rw [comap] at mem
  exact Ideal.dvd_span_singleton.mpr mem

end IsDedekindDomain.HeightOneSpectrum
