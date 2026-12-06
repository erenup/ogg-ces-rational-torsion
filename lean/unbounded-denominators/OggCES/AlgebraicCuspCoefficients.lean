module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.FieldTheory.AlgebraicClosure

/-! Algebraicity of the coefficients of a formal branch, including
branches at a multiple root of the reduced equation. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.AlgebraicBranch
open Polynomial
open scoped Polynomial PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A nonzero algebraic equation with coefficients in the original
q-series ring. -/
def HasEquation (K : Type*) [Field K] [Algebra K L] (u : PowerSeries L) : Prop :=
  ∃ P : (PowerSeries K)[X], P ≠ 0 ∧ P.eval₂ (PowerSeries.map (algebraMap K L)) u = 0

theorem algebraic_constant {u : PowerSeries L} (eqn : HasEquation K u) :
    IsAlgebraic K (PowerSeries.constantCoeff u) := by
  obtain ⟨P,hP,zero⟩ := eqn
  let π : (PowerSeries K)[X] := C PowerSeries.X
  have prime : Prime π := prime_C_iff.mpr PowerSeries.prime_X
  obtain ⟨Q,hQ,prim⟩ := (FiniteMultiplicity.of_prime_left prime hP).exists_eq_pow_mul_and_not_dvd
  have nz : Q.map PowerSeries.constantCoeff ≠ 0 := by
    intro e
    apply prim
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro n
    apply PowerSeries.X_dvd_iff.mpr
    simpa only [coeff_map,coeff_zero] using congrArg (fun S : K[X] ↦ S.coeff n) e
  have h : Q.eval₂ (PowerSeries.map (algebraMap K L)) u = 0 := by
    rw [hQ,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,PowerSeries.map_X] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  refine ⟨Q.map PowerSeries.constantCoeff,nz,?_⟩
  have ev := congrArg (fun v : PowerSeries L ↦ PowerSeries.constantCoeff v) h
  rw [map_zero,Polynomial.hom_eval₂] at ev
  rw [Polynomial.aeval_def,Polynomial.eval₂_map]
  have comm : (algebraMap K L).comp PowerSeries.constantCoeff =
      (PowerSeries.constantCoeff (R := L)).comp (PowerSeries.map (algebraMap K L)) := by
    apply RingHom.ext
    intro a
    simpa only [RingHom.comp_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (PowerSeries.coeff_map (algebraMap K L) 0 a).symm
  rwa [comm]

/-- Remove a known constant coefficient from the branch and divide by q.
Substituting qY+a into a nonzero equation preserves its nonvanishing. -/
theorem tail_equation {u : PowerSeries L} (eqn : HasEquation K u) (a : K)
    (ha : algebraMap K L a = PowerSeries.constantCoeff u) :
    HasEquation K (PowerSeries.mk fun i ↦ u.coeff (i+1)) := by
  obtain ⟨P,hP,e⟩ := eqn
  let b : (PowerSeries K)[X] := C PowerSeries.X * X + C (PowerSeries.C a)
  refine ⟨P.comp b,?_,?_⟩
  · intro zero
    obtain h | ⟨_,bad⟩ := Polynomial.comp_eq_zero_iff.mp zero
    · exact hP h
    · exact (PowerSeries.X_ne_zero (R := K)) (by simpa [b] using congrArg (fun B : (PowerSeries K)[X] ↦ B.coeff 1) bad)
  · rw [← Polynomial.eval_map,Polynomial.map_comp,Polynomial.eval_comp]
    have ev : (b.map (PowerSeries.map (algebraMap K L))).eval
        (PowerSeries.mk fun i ↦ u.coeff (i+1)) = u := by
      simp only [b,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
        PowerSeries.map_X,PowerSeries.map_C,ha]
      exact (PowerSeries.eq_X_mul_shift_add_const u).symm
    rwa [ev,Polynomial.eval_map]

theorem extend_equation (E : IntermediateField K L) {u : PowerSeries L} (h : HasEquation K u) :
    HasEquation E u := by
  obtain ⟨P,nP,ev⟩ := h
  let k := PowerSeries.map (algebraMap K E)
  refine ⟨P.map k,fun e ↦ nP ((Polynomial.map_injective _ (PowerSeries.map_injective _ (RingHom.injective _))) (e.trans (Polynomial.map_zero _).symm)),?_⟩
  rw [Polynomial.eval₂_map]
  have eq : (PowerSeries.map (algebraMap E L)).comp k = PowerSeries.map (algebraMap K L) := by
    rw [← PowerSeries.map_comp,IsScalarTower.algebraMap_eq K E L]
  rwa [eq]

/-- All Taylor coefficients of any branch solving a nonzero equation
over K[[q]] are algebraic over K. -/
theorem coefficients {u : PowerSeries L} (eqn : HasEquation K u) (n : ℕ) :
    IsAlgebraic K (u.coeff n) := by
  let E := algebraicClosure K L
  have constant {v : PowerSeries L} (h : HasEquation E v) : PowerSeries.constantCoeff v ∈ E :=
    mem_algebraicClosure_iff'.mpr (isIntegral_trans _ (algebraic_constant h).isIntegral)
  have all (n : ℕ) (v : PowerSeries L) (h : HasEquation E v) : v.coeff n ∈ E := by
    induction n generalizing v with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using constant h
    | succ i ih =>
      have tail := tail_equation h (⟨_,constant h⟩ : E) rfl
      simpa only [PowerSeries.coeff_mk] using ih _ tail
  exact mem_algebraicClosure_iff.mp (all n u (extend_equation E eqn))

end OggCES.CDT.AlgebraicBranch
