import OggCES.FourierGalois
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Finiteness of a Fourier field embedding after extending the constants

A finite map between rational Fourier fields remains finite after extending the constants
if the resulting map commutes with the two embeddings of rational functions.
-/

section
noncomputable section

namespace OggCES.J0.FourierGalois

open IntermediateField Polynomial
open scoped IntermediateField

private theorem finite_of_generators {F E A B k : Type*}
    [Field F] [Field E] [Field A] [Field B] [Field k] [CharZero F]
    [Algebra k A] [Algebra k B] (f : F →+* E) (g : A →ₐ[k] B)
    (i : F →+* A) (j : E →+* B) (comm : ∀ x, g (i x) = j (f x))
    (gen : Subfield.closure (Set.range j ∪ Set.range (algebraMap k B)) = ⊤)
    (hf : f.Finite) : g.toRingHom.Finite ∧
      (letI := f.toAlgebra
       letI := g.toRingHom.toAlgebra
       Module.finrank A B ≤ Module.finrank F E) := by
  let := f.toAlgebra
  let := g.toRingHom.toAlgebra
  have : FiniteDimensional F E := hf
  let b := Field.powerBasisOfFiniteOfSeparable F E
  let z := j b.gen
  let U := IntermediateField.adjoin A {z}
  have square : (algebraMap A B).comp i = j.comp (algebraMap F E) := RingHom.ext comm
  have mapped (q : F[X]) : j (aeval b.gen q) = aeval z (q.map i) :=
    map_aeval_eq_aeval_map square q b.gen
  have hz : IsIntegral A z := by
    obtain ⟨q, hq, he⟩ := b.isIntegral_gen
    change aeval b.gen q = 0 at he
    exact ⟨q.map i, hq.map _, (mapped q).symm.trans (by rw [he, map_zero])⟩
  have top : U = ⊤ := by
    apply IntermediateField.toSubfield_injective
    apply top_unique
    rw [← gen, Subfield.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨c, rfl⟩)
    · obtain ⟨q, rfl⟩ := b.exists_eq_aeval' x
      rw [mapped]
      have incl : Algebra.adjoin A {z} ≤ U.toSubalgebra :=
        Algebra.adjoin_le (fun _ hx ↦ IntermediateField.subset_adjoin A _ hx)
      exact incl (Polynomial.aeval_mem_adjoin_singleton A z)
    · rw [← g.commutes c]
      exact U.algebraMap_mem _
  have : FiniteDimensional A U := IntermediateField.adjoin.finiteDimensional hz
  refine ⟨Module.Finite.of_surjective U.val.toLinearMap (fun x ↦
    ⟨⟨x, (show x ∈ U from top.symm ▸ IntermediateField.mem_top)⟩, rfl⟩), ?_⟩
  have he := ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv).toLinearEquiv
  have hm := minpoly.monic b.isIntegral_gen
  have hroot : aeval z ((minpoly F b.gen).map i) = 0 := by
    rw [← mapped, minpoly.aeval, map_zero]
  calc
    Module.finrank A B = Module.finrank A U := he.finrank_eq.symm
    _ = (minpoly A z).natDegree := IntermediateField.adjoin.finrank hz
    _ ≤ ((minpoly F b.gen).map i).natDegree :=
      natDegree_le_of_dvd (minpoly.dvd A z hroot) (hm.map i).ne_zero
    _ = Module.finrank F E := by rw [hm.natDegree_map, b.natDegree_minpoly, b.finrank]

/-- Finiteness of a map of level fields can be checked before extending the coefficients. -/
theorem finite_constant_extension (k : Type*) [Field k] [CharZero k] {M N : ℕ}
    (hM : M ≠ 0) (hN : N ≠ 0)
    (f : JFourier.generatedField ℚ M hM →+* JFourier.generatedField ℚ N hN)
    (g : JFourier.generatedField k M hM →ₐ[k] JFourier.generatedField k N hN)
    (comm : ∀ x, g (rationalInclusion k M hM x) = rationalInclusion k N hN (f x))
    (hf : f.Finite) : g.toRingHom.Finite :=
  (finite_of_generators f g _ _ comm (constants_generate k N hN) hf).1

/-- Extending the field of Fourier coefficients cannot increase the degree of a finite
map between two level fields. -/
theorem finrank_constant_extension_le (k : Type*) [Field k] [CharZero k] {M N : ℕ}
    (hM : M ≠ 0) (hN : N ≠ 0)
    (f : JFourier.generatedField ℚ M hM →+* JFourier.generatedField ℚ N hN)
    (g : JFourier.generatedField k M hM →ₐ[k] JFourier.generatedField k N hN)
    (comm : ∀ x, g (rationalInclusion k M hM x) = rationalInclusion k N hN (f x))
    (hf : f.Finite) :
    letI := f.toAlgebra
    letI := g.toRingHom.toAlgebra
    Module.finrank (JFourier.generatedField k M hM) (JFourier.generatedField k N hN) ≤
      Module.finrank (JFourier.generatedField ℚ M hM) (JFourier.generatedField ℚ N hN) :=
  (finite_of_generators f g _ _ comm (constants_generate k N hN) hf).2

end OggCES.J0.FourierGalois
