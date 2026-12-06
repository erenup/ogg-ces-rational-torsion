module

public import OggCES.LaurentEvaluation
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.NumberTheory.FunctionField

/-! # The finite separable extension defined by the two actual Fourier generators -/

@[expose] public section
noncomputable section

namespace OggCES.J0.JFourier

open Polynomial UpperHalfPlane LaurentDescent IntermediateField
open scoped IntermediateField MatrixGroups RatFunc

abbrev jSeries : LaurentSeries ℚ := asLaurent ℚ IntegralFourier.j
abbrev jSeriesN (N : ℕ) (hN : N ≠ 0) : LaurentSeries ℚ :=
  asLaurent ℚ (IntegralFourier.substitute N hN IntegralFourier.j)

/-- Project the coefficients of a monic complex relation with a rational linear
functional fixing 1. The prescribed leading coefficient is retained literally. -/
theorem monic_relation_descent (x y : LaurentSeries ℚ) (P : ℂ[X][X]) (monic : P.Monic)
    (vanishes : eval₂vars (complexify x) (complexify y) P = 0) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ eval₂vars x y Q = 0 := by
  classical
  obtain ⟨D, fix⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)
  let m := P.natDegree
  choose p ep using fun i : ℕ ↦ project_eval D x (P.coeff i)
  let c (i : ℕ) : ℚ[X] := if i = m then 1 else p i
  have hcoeff (i : ℕ) :
      project D ((P.coeff i).eval₂ HahnSeries.C (complexify x)) = (c i).eval₂ HahnSeries.C x := by
    by_cases hi : i = m
    · subst i
      have top : P.coeff m = 1 := monic
      have DC := project_C D 1
      simpa [top, c, fix] using DC
    · simpa [c, hi] using ep i
  let Q := ofFn (m+1) (fun i ↦ c i)
  have hi : Q.natDegree ≤ m := Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos m) _)
  have tc : Q.coeff m = 1 := by simp [Q,c]
  refine ⟨Q, monic_of_natDegree_le_of_coeff_eq_one m hi tc,
    natDegree_eq_of_le_of_coeff_ne_zero hi (tc ▸ one_ne_zero), ?_⟩
  have h := congrArg (project D) vanishes
  change project D (P.eval₂ (eval₂RingHom HahnSeries.C (complexify x)) (complexify y)) = project D 0 at h
  rw [eval₂_eq_sum_range, map_sum, map_zero] at h
  simp only [coe_eval₂RingHom, ← map_pow, project_mul_complexify, hcoeff] at h
  change Q.eval₂ (eval₂RingHom HahnSeries.C x) y = 0
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hi)]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i mem
  rw [show Q.coeff i = c i from ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp mem)]
  rfl

/-- A monic rational polynomial relation for the actual Laurent expansions of j(z)
and j(Nz), obtained from the analytic product over the Γ₀(N)-cosets. -/
theorem exists_monic_rational_modular_equation (N : ℕ) (hN : N ≠ 0) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ eval₂vars jSeries (jSeriesN N hN) Q = 0 := by
  classical
  let _ : NeZero N := ⟨hN⟩
  let _ : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex
  let hn := Nat.pos_of_ne_zero hN
  obtain ⟨P, hm, hP⟩ := exists_analyticModularPolynomial N
  have van : ∀ z : ℍ, evaluateOnGammaZero hn P z = 0 := by
    intro z
    change Polynomial.eval (analyticJ (dilatePoint N hn z)) _ = 0
    rw [hP, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : GammaZeroCosets N))
    simp [analyticJBranch_mk]
  have ce := LaurentEvaluation.eval₂vars_eq_zero hn P van
  have eqn : eval₂vars (complexify jSeries) (complexify (jSeriesN N hN)) P = 0 := by
    simpa only [jSeries, jSeriesN, complexify_asLaurent] using ce
  obtain ⟨Q, hQ, _, rel⟩ := monic_relation_descent _ _ P hm eqn
  exact ⟨Q, hQ, rel⟩

section ChangeCoefficients

local instance {k : Type*} [Field k] [CharZero k] : CharZero (LaurentSeries k) :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : k →+* LaurentSeries k)) HahnSeries.C_injective

/-- Evaluation of rational bivariate polynomials commutes with arbitrary field maps. -/
theorem map_rational_eval {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (g : K →+* L) (a b : K) (Q : ℚ[X][X]) :
    g (Q.eval₂ (eval₂RingHom (Rat.castHom K) a) b) =
      Q.eval₂ (eval₂RingHom (Rat.castHom L) (g a)) (g b) := by
  rw [hom_eval₂]
  congr 1
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, coe_eval₂RingHom, hom_eval₂]
  rw [Subsingleton.elim (g.comp (Rat.castHom K)) (Rat.castHom L)]

/-- The rational plane equation already holds in the fraction field of integral Fourier
series, so it may be transported by any realization of these fractions. -/
theorem integral_fraction_modular_equation (N : ℕ) (hN : N ≠ 0) :
    ∃ Q : ℚ[X][X], Q.Monic ∧
      Q.eval₂ (eval₂RingHom (Rat.castHom IntegralFourier.K) IntegralFourier.j)
        (IntegralFourier.substitute N hN IntegralFourier.j) = 0 := by
  obtain ⟨Q, hQ, rel⟩ := exists_monic_rational_modular_equation N hN
  refine ⟨Q, hQ, (asLaurent ℚ).injective ?_⟩
  rw [map_zero, map_rational_eval,
    Subsingleton.elim (Rat.castHom (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)]
  exact rel

/-- One monic equation works after every characteristic-zero change of coefficients. -/
theorem modular_equation_over (N : ℕ) (hN : N ≠ 0) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ ∀ (k : Type*) [Field k] [CharZero k],
      Q.eval₂ (eval₂RingHom (Rat.castHom (LaurentSeries k)) (asLaurent k IntegralFourier.j))
        (asLaurent k (IntegralFourier.substitute N hN IntegralFourier.j)) = 0 := by
  obtain ⟨Q, hQ, rel⟩ := integral_fraction_modular_equation N hN
  refine ⟨Q, hQ, fun k _ _ ↦ ?_⟩
  rw [← map_rational_eval, rel, map_zero]

end ChangeCoefficients

/-- The second generator is integral over the rational field generated by j. -/
theorem integral_over_j (N : ℕ) (hN : N ≠ 0) : IsIntegral ℚ⟮jSeries⟯ (jSeriesN N hN) := by
  obtain ⟨Q, monic, hQ⟩ := exists_monic_rational_modular_equation N hN
  let j : ℚ⟮jSeries⟯ := AdjoinSimple.gen ℚ jSeries
  let ev : ℚ[X] →+* ℚ⟮jSeries⟯ := (aeval j).toRingHom
  refine ⟨Q.map ev, monic.map ev, ?_⟩
  rw [eval₂_map]
  change Q.eval₂ ((algebraMap ℚ⟮jSeries⟯ (LaurentSeries ℚ)).comp ev) (jSeriesN N hN) = 0
  suffices (algebraMap ℚ⟮jSeries⟯ (LaurentSeries ℚ)).comp ev =
      eval₂RingHom HahnSeries.C jSeries by rw [this]; exact hQ
  apply Polynomial.ringHom_ext
  · intro a
    simp [ev]
  · simp [ev, j, AdjoinSimple.coe_gen]

theorem jSeries_transcendental : Transcendental ℚ jSeries := by
  let e := (asLaurent ℚ).toRatAlgHom
  exact fun h ↦ IntegralFourier.j_transcendental ((isAlgebraic_algHom_iff e e.injective).mp h)

/-- The same generated field expressed as a simple extension of ℚ(j). -/
abbrev jExtension (N : ℕ) (hN : N ≠ 0) : IntermediateField ℚ⟮jSeries⟯ (LaurentSeries ℚ) :=
  ℚ⟮jSeries⟯⟮jSeriesN N hN⟯

theorem jExtension_mem_iff (N : ℕ) (hN : N ≠ 0) (u : LaurentSeries ℚ) :
    u ∈ jExtension N hN ↔ u ∈ generatedField ℚ N hN :=
  SetLike.ext_iff.mp (adjoin_simple_adjoin_simple ℚ jSeries (jSeriesN N hN)) u

theorem jExtension_finite (N : ℕ) (hN : N ≠ 0) : FiniteDimensional ℚ⟮jSeries⟯ (jExtension N hN) :=
  IntermediateField.adjoin.finiteDimensional (integral_over_j N hN)

def transcendentalCoordinate {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x : L) (h : Transcendental F x) : RatFunc F ≃+* F⟮x⟯ :=
  (RatFunc.algEquivOfTranscendental x h).toRingEquiv

private theorem transcendentalCoordinate_X {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x : L) (h : Transcendental F x) : ((transcendentalCoordinate x h RatFunc.X : F⟮x⟯) : L) = x :=
  RatFunc.algEquivOfTranscendental_X x h

/-- The transcendental coordinate of the normalized line is the actual Fourier expansion of j. -/
def jCoordinate : RatFunc ℚ ≃+* ℚ⟮jSeries⟯ :=
  transcendentalCoordinate jSeries jSeries_transcendental

def rationalBase (N : ℕ) (hN : N ≠ 0) : RatFunc ℚ →+* jExtension N hN :=
  (algebraMap ℚ⟮jSeries⟯ (jExtension N hN)).comp jCoordinate.toRingHom

@[simp] theorem rationalBase_X (N : ℕ) (hN : N ≠ 0) :
    ((rationalBase N hN RatFunc.X : jExtension N hN) : LaurentSeries ℚ) = jSeries := by
  rw [rationalBase, RingHom.comp_apply, IntermediateField.coe_algebraMap_apply,
    IntermediateField.algebraMap_apply]
  change ((transcendentalCoordinate jSeries jSeries_transcendental RatFunc.X : ℚ⟮jSeries⟯) :
    LaurentSeries ℚ) = jSeries
  exact transcendentalCoordinate_X jSeries jSeries_transcendental

def polynomialBase (N : ℕ) (hN : N ≠ 0) : ℚ[X] →+* jExtension N hN :=
  (rationalBase N hN).comp (algebraMap ℚ[X] (RatFunc ℚ))

/-- With X sent to j, the actual level-N field is finite and separable over the rational
function field. The scalar tower is the one used to normalize the affine j-line. -/
theorem jExtension_functionField (N : ℕ) (hN : N ≠ 0) :
    letI := (rationalBase N hN).toAlgebra
    letI := (polynomialBase N hN).toAlgebra
    IsScalarTower ℚ[X] (RatFunc ℚ) (jExtension N hN) ∧
      FunctionField ℚ (jExtension N hN) ∧ Algebra.IsSeparable (RatFunc ℚ) (jExtension N hN) := by
  let := (rationalBase N hN).toAlgebra
  let := (polynomialBase N hN).toAlgebra
  let := jExtension_finite N hN
  have : FunctionField ℚ (jExtension N hN) := by
    apply Module.Finite.of_equiv_equiv jCoordinate.symm (RingEquiv.refl _)
    apply RingHom.ext
    intro a
    change algebraMap ℚ⟮jSeries⟯ (jExtension N hN) (jCoordinate (jCoordinate.symm a)) = _
    rw [jCoordinate.apply_symm_apply]
    rfl
  exact ⟨IsScalarTower.of_algebraMap_eq' rfl, inferInstance, inferInstance⟩

end OggCES.J0.JFourier
