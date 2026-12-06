import OggCES.CDTOrbitDenominators
import OggCES.GammaOneDilationPullback
import Definitions.Def_ModularCurve_X1DegeneracyPullback
import Theorems.Thm_AlgebraicCurve_finiteAlong_comp
import Theorems.Thm_AlgebraicCurve_finrankAlong_comp
import Theorems.Thm_ModularCurve_finiteAlong_heckeBetaOneBar_of_heckeBetaOneDefined
import Theorems.Thm_ModularCurve_finiteAlong_x1x0LevelInclBar
import Theorems.Thm_ModularCurve_finrankAlong_heckeAlphaOneBar
import Theorems.Thm_ModularCurve_finrankAlong_heckeBetaOneBar
import Theorems.Thm_ModularCurve_qExpand_mem_x1x0FunctionFieldC_mul_of_mem

/-! # Identification with the geometric degeneracy map on X₁ -/

noncomputable section

namespace OggCES.J1.Dilation

open AlgebraicCurve CongruenceSubgroup ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier

private theorem ambientMap_coeff_int (f : LaurentSeries ℚ) (i : ℤ) :
    (ambientMap f).coeff (i : ℚ) = (f.coeff i : ℂ) := by
  simpa only [ambientMap, RingHom.comp_apply, Nat.cast_one, div_one, FourierBaseChange.coefficients_apply] using
    CDT.WeakFields.laurentAt_coeff_at one_pos (FourierBaseChange.coefficients ℂ f) i

/-- The arithmetic tower construction has the usual q ↦ qʳ expansion. -/
theorem dilationPull_qExpand {r M : ℕ} [NeZero r] [NeZero M] [NeZero (r*M)] (hr : 0 < r)
    (f : x1FunctionField M) : (dilationPull hr f).val = qExpand ℚ r f.val := by
  have eqn : divideHahn hr (ambientMap (dilationPull hr f).val) = ambientMap f.val :=
    congrArg Subtype.val (divide_dilationPull hr f)
  have nr : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  ext i
  have at_i := congrArg (fun x : PuiseuxAmbient ↦ x.coeff ((i : ℚ)/r)) eqn
  change (divideHahn hr _).coeff ((i : ℚ)/r) = _ at at_i
  rw [divideHahn_coeff, ambientMap_coeff_int] at at_i
  by_cases dvd : (r : ℤ) ∣ i
  · obtain ⟨k, rfl⟩ := dvd
    have coord : ((((r : ℤ)*k : ℤ) : ℚ)/(r : ℚ)) = (k : ℚ) := by
      push_cast
      field_simp
    rw [coord, ambientMap_coeff_int] at at_i
    rw [qExpand_coeff_mul]
    exact_mod_cast at_i
  · have off (j : ℤ) : (j : ℚ) ≠ (i : ℚ)/r := by
      intro h
      apply dvd
      refine ⟨j, ?_⟩
      have h' := (eq_div_iff nr).mp h
      exact_mod_cast (mul_comm (r : ℚ) (j : ℚ) ▸ h'.symm : (i : ℚ) = (r : ℚ)*j)
    have hz : (ambientMap f.val).coeff ((i : ℚ)/r) = 0 :=
      CDT.WeakFields.laurentAt_coeff_off one_pos (FourierBaseChange.coefficients ℂ f.val)
        (by simpa only [Nat.cast_one, div_one] using off)
    rw [hz] at at_i
    rw [qExpand_coeff_of_not_dvd r _ dvd]
    exact_mod_cast at_i

/-- The beta degeneracy map is defined at every prime, including primes dividing the level. -/
theorem prime_beta_defined (M p : ℕ) [NeZero M] [Fact p.Prime] : HeckeBetaOneDefined M p := by
  intro y hy
  have h₁ := x1FunctionFieldC_le_x1x0 ℚ M (M*1) hy
  simpa only [Nat.mul_one] using qExpand_mem_x1x0FunctionFieldC_mul_of_mem M 1 p h₁

/-- After extension of constants the geometric map and the rational tower map agree on each
rational function, as Laurent series over the new coefficient field. -/
theorem x1LevelSubstBar_dilationPull (L : Type*) [Field L] [Algebra ℚ L]
    {M p : ℕ} [NeZero M] [Fact p.Prime] [NeZero (p*M)] (f : x1FunctionField M) :
    let h : M*p ∣ p*M := (Nat.mul_comm M p) ▸ dvd_refl _
    let fL : laurentBaseChange L (x1FunctionField M) :=
      ⟨coeffEmb L f.val, coeffEmb_mem_laurentBaseChange L f.property⟩
    (x1LevelSubstBar L p h fL).val = coeffEmb L (dilationPull (Fact.out : p.Prime).pos f).val := by
  dsimp only
  rw [coe_x1LevelSubstBar_of L p _ (prime_beta_defined M p), dilationPull_qExpand]
  apply HahnSeries.ext
  funext i
  by_cases dvd : (p : ℤ) ∣ i
  · obtain ⟨k, rfl⟩ := dvd
    change (qExpand L p (coeffEmb L f.val)).coeff _ = algebraMap ℚ L ((qExpand ℚ p f.val).coeff _)
    rw [qExpand_coeff_mul, qExpand_coeff_mul]
    rfl
  · change (qExpand L p (coeffEmb L f.val)).coeff i = algebraMap ℚ L ((qExpand ℚ p f.val).coeff i)
    rw [qExpand_coeff_of_not_dvd p _ dvd, qExpand_coeff_of_not_dvd p _ dvd, map_zero]

theorem finiteAlong_prime_substitution (L : Type*) [Field L] [Algebra ℚ L]
    {M N p : ℕ} [NeZero M] [NeZero N] [Fact p.Prime] (h : M*p ∣ N) :
    FiniteAlong L (x1LevelSubstBar L p h) :=
  finiteAlong_comp _ _ (finiteAlong_heckeBetaOneBar_of_heckeBetaOneDefined L M p
    (prime_beta_defined M p)) (finiteAlong_x1x0LevelInclBar L p h)

/-- The two prime degeneracy maps have the same degree even at a prime dividing the level. -/
theorem finrankAlong_prime_substitution (L : Type*) [Field L] [Algebra ℚ L]
    {M N p : ℕ} [NeZero M] [NeZero N] [Fact p.Prime] (h : M*p ∣ N) :
    finrankAlong L (x1LevelSubstBar L p h) =
      finrankAlong L (x1LevelInclBar L ((dvd_mul_right M p).trans h)) := by
  have alpha : x1LevelInclBar L ((dvd_mul_right M p).trans h) =
      (x1x0LevelInclBar L p h).comp (heckeAlphaOneBar L M p) := by
    ext x : 1
    apply Subtype.ext
    rw [coe_x1LevelInclBar, AlgHom.comp_apply, coe_x1x0LevelInclBar, coe_heckeAlphaOneBar]
  rw [alpha, x1LevelSubstBar, finrankAlong_comp, finrankAlong_comp, finrankAlong_heckeAlphaOneBar,
    finrankAlong_heckeBetaOneBar _ _ _ (prime_beta_defined M p)]

end OggCES.J1.Dilation
