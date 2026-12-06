import OggCES.GammaZeroSquarefreeCuspWidths
import OggCES.CuspidalRepresentativesAgree
import Theorems.Thm_ModularCurve_laurentBaseChange_modularFunctionFieldFull_eq_modularFunctionFieldFullC

/-! # The two cuspidal subgroups of J₀(N) at squarefree level -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve

private def separatesPoles {K E : Type*} [Field K] [Field E] [Algebra K E] (j : E) : Prop :=
  ∀ v w : Place K E, v.ord j < 0 → v.ord j = w.ord j → v = w

private theorem separates_of_field_eq {K E : Type*} [Field K] [Field E] [Algebra K E]
    {A B : IntermediateField K E} (h : A = B) (j : A)
    (sep : separatesPoles (K := K) (IntermediateField.equivOfEq h j)) : separatesPoles (K := K) j := by
  subst B
  exact sep

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "E" => modularFunctionFieldBar N

theorem jBar_series : (CharPModel.jBar N).val = jqModC C := by
  change coeffEmb C jq = _
  rw [← jqModC_rat]
  exact map_jqModC (algebraMap ℚ C)

private theorem jBar_fixed (σ : Gal(C/ℚ)) : arithmeticGalois F₀ σ • CharPModel.jBar N = CharPModel.jBar N := by
  apply Subtype.ext
  rw [coe_arithmeticGalois_smul, jBar_series]
  exact map_jqModC (σ : C →+* C)

/-- The arithmetic Galois group fixes every individual geometric cusp of X₀(N)
when the level is squarefree. The order of its pole of j determines the place. -/
theorem arithmeticGalois_fixes_squarefree_cusp (level : Squarefree N) (σ : Gal(C/ℚ))
    (v : Place C E) (pole : v.ord (CharPModel.jBar N) < 0) : arithmeticGalois F₀ σ • v = v := by
  have eqn := laurentBaseChange_modularFunctionFieldFull_eq_modularFunctionFieldFullC C N
  have matchJ : IntermediateField.equivOfEq eqn (CharPModel.jBar N) = ⟨jqModC C, jqModC_mem_full C N⟩ :=
    Subtype.ext (jBar_series N)
  have sep : separatesPoles (K := C) (CharPModel.jBar N) := by
    apply separates_of_field_eq eqn
    rw [matchJ]
    exact pole_eq_of_order_eq_squarefree C N (by exact_mod_cast NeZero.ne N) level
  have ord := SemilinearAut.ord_smul (arithmeticGalois F₀ σ) v (CharPModel.jBar N)
  rw [jBar_fixed] at ord
  exact (sep _ _ pole ord.symm).symm

/-- Every geometric cuspidal divisor of degree zero at squarefree level is
itself invariant under the arithmetic Galois action. -/
theorem geometricDivisors_eq_rationalDivisors_of_squarefree (level : Squarefree N) :
    geometricDivisors N = rationalDivisors N := by
  apply le_antisymm _ (fun _ h => h.1)
  intro D hD
  refine ⟨hD, fun σ => ?_⟩
  let g := arithmeticGalois F₀ σ
  apply Finsupp.ext
  intro v
  by_cases pole : v.ord (CharPModel.jBar N) < 0
  · have fixed : g • v = v := arithmeticGalois_fixes_squarefree_cusp N level σ v pole
    simpa only [fixed] using SemilinearAut.divisor_smul_apply_smul g D.val v
  · have ord := SemilinearAut.ord_smul g (g⁻¹ • v) (CharPModel.jBar N)
    rw [smul_inv_smul, show g • CharPModel.jBar N = _ from jBar_fixed N σ] at ord
    rw [SemilinearAut.divisor_smul_apply, hD v (le_of_not_gt pole), hD _ (ord ▸ le_of_not_gt pole)]

theorem geometricClasses_eq_rationalClasses_of_squarefree (level : Squarefree N) :
    geometricClasses N = rationalClasses N := by
  unfold geometricClasses rationalClasses
  rw [geometricDivisors_eq_rationalDivisors_of_squarefree N level]

end ModularCurve.Cuspidal

namespace OggCES.J0.UpstreamModular
open ModularCurve

/-- The second equality in Theorem A, on the entire group for every squarefree
level including mixed levels in the range of Yoo’s theorem. -/
theorem geometricCuspidalPoints_eq_rationalCuspidalPoints_of_squarefree (N : ℕ) [NeZero N] (level : Squarefree N) :
    geometricCuspidalPoints N = rationalCuspidalPoints N := by
  have matchJ : CharPModel.jBar N = geometricJ N :=
    Subtype.ext ((Cuspidal.jBar_series N).trans (geometricJ_series N).symm)
  ext x
  rw [mem_rationalCuspidalPoints_iff_invariant_representative, ← Cuspidal.geometricClasses_eq_rationalClasses_of_squarefree N level]
  change x ∈ (poleClasses (k := AlgebraicClosure ℚ) (geometricJ N)).comap _ ↔ _
  rw [← matchJ]
  rfl

end OggCES.J0.UpstreamModular
