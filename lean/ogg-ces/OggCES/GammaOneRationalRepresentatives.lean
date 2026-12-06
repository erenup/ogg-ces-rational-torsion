import OggCES.BoundedDivisorRepresentatives
import OggCES.LaurentPrincipalGenerators
import OggCES.GammaOneArithmeticCusp
import Theorems.Thm_ModularCurve_essFiniteType_x1FunctionFieldBar
import Theorems.Thm_ModularCurve_isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1

/-! # Descent of divisors and rational functions on the arithmetic X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve RationalCurveDivisors
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "F₀" => x1FunctionField N
local notation "E" => x1FunctionFieldBar N

local instance curve : IsCurveOver (AlgebraicClosure ℚ) ↥(x1FunctionFieldBar N) :=
  isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C N
local instance finiteType : Algebra.EssFiniteType (AlgebraicClosure ℚ) ↥(x1FunctionFieldBar N) :=
  essFiniteType_x1FunctionFieldBar N

/-- Every rational Jacobian point admits a Galois-invariant degree-zero divisor
representative. The unique effective twist at infinity descends its divisor. -/
theorem exists_invariant_divisor (x : rationalJOne N) :
    ∃ D : GeometricDegreeZero N, Pic0.mk D = x.val ∧
      ∀ σ : GaloisGroup, arithmeticGalois F₀ σ • D.val = D.val := by
  obtain ⟨B,hB⟩ := Pic0.mk_surjective x.val
  obtain ⟨m,D,⟨rep,eff⟩,uniq⟩ := exists_unique_effective_twist (infinityPlace N)
    (geometric_place_degree N _) B
  refine ⟨D,rep.trans hB,fun σ ↦ ?_⟩
  let g := arithmeticGalois F₀ σ
  have c : Pic0.mk (SemilinearAut.degZeroSMulHom g D) = Pic0.mk B := by
    rw [← SemilinearAut.pic0_smul_mk,rep,hB]
    exact x.property σ
  have e : 0 ≤ g • (D.val + Finsupp.single (infinityPlace N) (m : ℤ)) := by
    intro v
    rw [SemilinearAut.divisor_smul_apply]
    exact eff (g⁻¹ • v)
  rw [smul_add,SemilinearAut.smul_single,show g • infinityPlace N = _ from infinity_fixed N σ] at e
  exact congrArg Subtype.val (uniq _ ⟨c,e⟩)

/-- A fixed principal divisor has a generator defined over ℚ. -/
theorem exists_rational_generator (D : Divisor C E) (principal : Divisor.IsPrincipal D)
    (fixed : ∀ σ : GaloisGroup, arithmeticGalois F₀ σ • D = D) :
    ∃ f : F₀, f ≠ 0 ∧ ∀ v : GeometricPlace N, D v = v.ord (rationalFunctionHom F₀ f) :=
  principal_generator_over_rat F₀ D principal fixed

/-- The geometric principal divisor of a nonzero rational function represents
zero and is fixed by the arithmetic Galois action. -/
theorem exists_invariant_principal {f : F₀} (hf : f ≠ 0) :
    ∃ D : GeometricDegreeZero N, Pic0.mk D = 0 ∧
      (∀ σ : GaloisGroup, arithmeticGalois F₀ σ • D.val = D.val) ∧
      ∀ v : GeometricPlace N, D.val v = v.ord (rationalFunctionHom F₀ f) := by
  let h := rationalFunctionHom F₀ f
  have hn : h ≠ 0 := (map_ne_zero _).mpr hf
  obtain ⟨D,orders,degree⟩ := HasPrincipalDivisors.exists_divisor (K := C) h hn
  refine ⟨⟨D,degree⟩, (QuotientAddGroup.eq_zero_iff _).mpr ⟨h,hn,orders⟩, ?_, orders⟩
  intro σ
  let g := arithmeticGalois F₀ σ
  have fixed : g • h = h := (mem_range_rationalFunctionHom_iff _ _).mp ⟨f,rfl⟩ σ
  ext v
  change (g • D) v = D v
  rw [SemilinearAut.divisor_smul_apply,orders,orders]
  have e := SemilinearAut.ord_smul g (g⁻¹ • v) h
  rw [smul_inv_smul,fixed] at e
  exact e.symm

end OggCES.J1.Cuspidal

