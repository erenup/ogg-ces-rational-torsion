import Theorems.Thm_Algebra_formallyUnramified_iff_traceForm_nondegenerate_of_finite
import Mathlib.RingTheory.Trace.Quotient

/-! # Trace-one coordinates on an étale quadratic algebra -/

noncomputable section
namespace OggCES.DyadicEtale

open IsLocalRing

attribute [local instance] Ideal.Quotient.field

/-- The residue algebra of a finite étale algebra can have several factors.
Its trace pairing still gives an integral element of trace one. -/
theorem exists_trace_one (R S : Type) [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S] [Algebra.FormallyUnramified R S]
    (hrank : Module.finrank R S = 2) : ∃ x : S, Algebra.trace R S x = 1 := by
  let m := maximalIdeal R
  let I := Ideal.map (algebraMap R S) m
  let b := Module.finBasisOfFinrankEq R S hrank
  let br := IsLocalRing.basisQuotient b
  let : m.IsMaximal := maximalIdeal.isMaximal R
  let : Nontrivial (S ⧸ I) := nontrivial_of_ne (br 0) 0 (br.ne_zero 0)
  let : Module.Finite (R ⧸ m) (S ⧸ I) := Module.Finite.of_basis br
  let : Algebra.FormallyUnramified (R ⧸ m) (S ⧸ I) := Algebra.FormallyUnramified.quotient_map S m
  have nd := (Algebra.formallyUnramified_iff_traceForm_nondegenerate_of_finite (R ⧸ m) (S ⧸ I)).mp
    inferInstance
  have ht : ∃ x : S, IsUnit (Algebra.trace R S x) := by
    by_contra! hn
    apply one_ne_zero (nd.1 (1 : S ⧸ I) ?_)
    intro w
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Algebra.traceForm_apply, one_mul, Algebra.trace_quotient_mk]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hn t)
  obtain ⟨t, u, hu⟩ := ht
  refine ⟨(↑u⁻¹ : R) • t, ?_⟩
  rw [map_smul, smul_eq_mul, ← hu, Units.inv_mul]

end OggCES.DyadicEtale
