module

public import OggCES.NonmonicEquationDescent
public import OggCES.ArithmeticCuspOrbit
public import Mathlib.Algebra.Polynomial.Lifts

/-! Nonmonic modular equations over a finite coefficient field, even when
the initial meromorphic branch is only known to have algebraic coefficients. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.WeakOrbit
open Polynomial HahnSeries LaurentDescent LaurentEquation
open WithZero
open scoped Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem finite_coefficients (P : L[X][X]) (alg : ∀ i j, IsAlgebraic K ((P.coeff i).coeff j)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ Q : E[X][X], Q.map (mapRingHom E.val.toRingHom) = P := by
  classical
  let S := P.support.biUnion fun i ↦ (P.coeff i).support.image (P.coeff i).coeff
  let E := IntermediateField.adjoin K (S : Set L)
  have hS : ∀ x ∈ S, IsIntegral K x := by
    intro x hx
    obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    exact (alg i j).isIntegral
  have incl (i j : ℕ) : (P.coeff i).coeff j ∈ E := by
    by_cases zero : (P.coeff i).coeff j = 0
    · rw [zero]; exact E.zero_mem
    · have hi : i ∈ P.support := Polynomial.mem_support_iff.mpr (fun e ↦ zero (by rw [e,Polynomial.coeff_zero]))
      exact IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr zero)⟩)
  refine ⟨E,IntermediateField.finiteDimensional_adjoin hS,?_⟩
  apply (Polynomial.lifts_iff_set_range _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro i
  apply (Polynomial.lifts_iff_set_range _).mp
  exact (Polynomial.lifts_iff_coeff_lifts _).mpr fun j ↦ ⟨⟨_,incl i j⟩,rfl⟩

private def restrictSeries (E : IntermediateField K L) (u : LaurentSeries L) (h : ∀ n, u.coeff n ∈ E) :
    LaurentSeries E where
  coeff n := ⟨_,h n⟩
  isPWO_support' := u.isPWO_support.mono fun _ ne z ↦ ne (Subtype.ext z)

theorem descend_arithmetic_equation {w : ℕ} (hw : 0<w) {u : LaurentSeries ℂ}
    (coeff : ∀ n, IsAlgebraic ℚ (u.coeff n)) (P : ℂ[X][X]) (np : P ≠ 0)
    (rel : eval₂vars (jAtWidth ℂ w hw) u P = 0) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∃ Q : E[X][X], Q ≠ 0 ∧
      eval₂vars (jAtWidth ℂ w hw) u (Q.map (mapRingHom E.val.toRingHom)) = 0 := by
  let A := algebraicClosure ℚ ℂ
  let a := restrictSeries A u fun n ↦ mem_algebraicClosure_iff.mpr (coeff n)
  have ea : change A.val.toRingHom a = u := by ext; rfl
  let i := P.natDegree
  let j := (P.coeff i).natDegree
  have nz : (P.coeff i).coeff j ≠ 0 := by
    simpa only [i,j,coeff_natDegree,ne_eq,Polynomial.leadingCoeff_eq_zero] using np
  obtain ⟨Q,nonzero,e⟩ := descend_nonmonic A.val.toRingHom (jAtWidth A w hw) a P i j nz
    (by simpa only [change_j,ea] using rel)
  let C := Q.map (mapRingHom A.val.toRingHom)
  have eqn := congrArg (change A.val.toRingHom) e
  rw [change_eval,change_j,ea,map_zero] at eqn
  have al (i j : ℕ) : IsAlgebraic ℚ ((C.coeff i).coeff j) := by
    simp only [C,coeff_map,coe_mapRingHom]
    change IsAlgebraic ℚ (((Q.coeff i).coeff j:A):ℂ)
    exact mem_algebraicClosure_iff.mp ((Q.coeff i).coeff j).property
  obtain ⟨E,dim,B,hB⟩ := finite_coefficients C al
  refine ⟨E,dim,B,?_,by rwa [hB]⟩
  intro z
  rw [z,Polynomial.map_zero] at hB
  have zc : (C.coeff i).coeff j = 0 := by rw [← hB,Polynomial.coeff_zero,Polynomial.coeff_zero]
  simp only [C,coeff_map,coe_mapRingHom,nonzero,map_one,one_ne_zero] at zc

/-- At every positive width the q-pole of j guarantees that substitution
of j preserves the nonzero leading coefficient of a modular equation. -/
theorem jAtWidth_transcendental (L : Type*) [Field L] [CharZero L] {w : ℕ} (hw : 0 < w) :
    Transcendental L (jAtWidth L w hw) := by
  let v := (Valued.v : Valuation (LaurentSeries L) ℤᵐ⁰)
  have pole : 1 < v (jAtWidth L w hw) := by
    by_contra! h
    have le : v (jAtWidth L w hw) ≤ WithZero.exp (-(0:ℤ)) := by simpa using h
    have zero := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero L).mp le (-(w:ℤ)) (by omega)
    exact one_ne_zero ((JFourier.leading_coeff_dilated L w hw.ne').symm.trans zero)
  intro alg
  obtain ⟨n,c,hn,_,e⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic alg
  have bound : v (algebraMap L (LaurentSeries L) c) ≤ WithZero.exp (-(0:ℤ)) := by
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero L).mpr
    intro i hi
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
    exact HahnSeries.coeff_single_of_ne hi.ne
  exact (one_lt_pow₀ pole hn.ne').not_ge (by simpa [e] using bound)

theorem common_field_of_equation {E : IntermediateField ℚ ℂ} {w : ℕ} (hw : 0 < w)
    [FiniteDimensional ℚ E] (u : LaurentSeries ℂ) (Q : E[X][X]) (nQ : Q ≠ 0)
    (rel : eval₂vars (jAtWidth ℂ w hw) u (Q.map (mapRingHom E.val.toRingHom)) = 0) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ n, u.coeff n ∈ F := by
  let ej : E[X] →+* LaurentSeries E := eval₂RingHom HahnSeries.C (jAtWidth E w hw)
  have inj : Function.Injective ej := by
    intro a b eq
    apply (transcendental_iff_injective.mp (jAtWidth_transcendental E hw))
    have ec : algebraMap E (LaurentSeries E) = HahnSeries.C := RingHom.ext (LaurentSeries.algebraMap_apply E)
    simpa only [ej,Polynomial.coe_eval₂RingHom,Polynomial.aeval_def,ec] using eq
  let m := change E.val.toRingHom
  have compatible : m.comp ej = (eval₂RingHom HahnSeries.C (jAtWidth ℂ w hw)).comp (mapRingHom E.val.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,ej,m,Polynomial.coe_mapRingHom,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.map_C]
      exact change_C _ _
    · simp [ej,m,change_j]
  have r : (Q.map ej).eval₂ m u = 0 := by rw [Polynomial.eval₂_map,compatible,← Polynomial.eval₂_map]; exact rel
  obtain ⟨F,dim,all⟩ := OggCES.CDT.AlgebraicBranch.common_laurent_field (Q.map ej)
    (fun e ↦ nQ ((Polynomial.map_injective _ inj) (e.trans (Polynomial.map_zero _).symm))) r
  have : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ F := Module.Finite.trans E F
  let inc : F →ₐ[ℚ] ℂ := { F.val.toRingHom with commutes' := fun q ↦ by simp }
  exact ⟨inc.fieldRange,(AlgEquiv.ofInjectiveField inc).toLinearEquiv.finiteDimensional,
    fun n ↦ ⟨⟨_,all n⟩,rfl⟩⟩

end OggCES.J0.WeakOrbit
