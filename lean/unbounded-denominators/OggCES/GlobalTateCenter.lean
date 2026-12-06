module

public import OggCES.LevelBaseChange
public import Mathlib.RingTheory.Valuation.Algebraic

/-! A single affine normalized j-line for all disk parameters. Its defining
Laurent series field and the structure map from L[X] are independent of β. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.GlobalTate

open Polynomial IntermediateField WithZero
open scoped Polynomial IntermediateField RatFunc Topology

section Global

variable (L : Type*) [Field L] [CharZero L]

abbrev j := JFourier.asLaurent L IntegralFourier.j
abbrev jN (N : ℕ) (hN : N ≠ 0) := JFourier.asLaurent L (IntegralFourier.substitute N hN IntegralFourier.j)
abbrev field (N : ℕ) (hN : N ≠ 0) := JFourier.generatedField L N hN
abbrev towerField (N : ℕ) (hN : N ≠ 0) := L⟮j L⟯⟮jN L N hN⟯

local instance : CharZero (LaurentSeries L) :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : L →+* LaurentSeries L)) HahnSeries.C_injective

/-- The pole at zero precludes any polynomial relation over the constant field. -/
theorem j_transcendental : Transcendental L (j L) := by
  let v := (Valued.v : Valuation (LaurentSeries L) ℤᵐ⁰)
  have pole : 1 < v (j L) := by
    by_contra! le
    have h : v (j L) ≤ exp (-(0:ℤ)) := by simpa using le
    have hc := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero L).mp h (-1) (by decide)
    have leading := JFourier.leading_coeff_dilated L 1 one_ne_zero
    rw [IntegralFourier.substitute_one] at leading
    simp [hc] at leading
  intro alg
  obtain ⟨n,c,hn,_,e⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic alg
  have bound : v (algebraMap L (LaurentSeries L) c) ≤ exp (-(0:ℤ)) := by
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero L).mpr
    intro i hi
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
    exact HahnSeries.coeff_single_of_ne hi.ne
  have le : v (j L)^n ≤ 1 := by simpa [e] using bound
  exact (one_lt_pow₀ pole hn.ne').not_ge le

private theorem jN_integral (N : ℕ) (hN : N ≠ 0) : IsIntegral L⟮j L⟯ (jN L N hN) := by
  let E := L⟮j L⟯
  let ev : Polynomial ℚ →+* E := Polynomial.eval₂RingHom (Rat.castHom E) (AdjoinSimple.gen L (j L))
  obtain ⟨Q,monic,rel⟩ := JFourier.modular_equation_over N hN
  refine ⟨Q.map ev,monic.map ev,?_⟩
  rw [Polynomial.eval₂_map]
  change Q.eval₂ ((algebraMap E (LaurentSeries L)).comp ev) _ = 0
  suffices (algebraMap E (LaurentSeries L)).comp ev =
      Polynomial.eval₂RingHom (Rat.castHom _) (j L) by rw [this]; exact rel L
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  simp [ev,AdjoinSimple.coe_gen]

def twoGeneratorsEquiv (N : ℕ) (hN : N ≠ 0) :
    towerField L N hN ≃+* field L N hN :=
  (IntermediateField.equivOfEq (adjoin_simple_adjoin_simple L (j L) (jN L N hN))).toRingEquiv

def coord : RatFunc L ≃ₐ[L] L⟮j L⟯ := RatFunc.algEquivOfTranscendental _ (j_transcendental L)

def rationalBase (N : ℕ) (hN : N ≠ 0) : RatFunc L →+* field L N hN :=
  (twoGeneratorsEquiv L N hN).toRingHom.comp
    ((algebraMap L⟮j L⟯ (towerField L N hN)).comp (coord L).toRingHom)

def polynomialBase (N : ℕ) (hN : N ≠ 0) : Polynomial L →+* field L N hN :=
  (rationalBase L N hN).comp (algebraMap (Polynomial L) (RatFunc L))

@[simp] theorem polynomialBase_X (N : ℕ) (hN : N ≠ 0) :
    (polynomialBase L N hN X).val = j L := by
  change (((coord L) (algebraMap L[X] (RatFunc L) X) : L⟮j L⟯) : LaurentSeries L) = j L
  rw [RatFunc.algebraMap_X]
  exact RatFunc.algEquivOfTranscendental_X _ _

@[simp] theorem polynomialBase_C (N : ℕ) (hN : N ≠ 0) (c : L) :
    polynomialBase L N hN (C c) = algebraMap L (field L N hN) c := by
  apply Subtype.ext
  change (((coord L) (algebraMap L[X] (RatFunc L) (C c)) : L⟮j L⟯) : LaurentSeries L) = _
  rw [RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C,(coord L).commutes]
  rfl

theorem functionField (N : ℕ) (hN : N ≠ 0) :
    letI := (rationalBase L N hN).toAlgebra
    letI := (polynomialBase L N hN).toAlgebra
    IsScalarTower L[X] (RatFunc L) (field L N hN) ∧
      FunctionField L (field L N hN) ∧ Algebra.IsSeparable (RatFunc L) (field L N hN) := by
  let := (rationalBase L N hN).toAlgebra
  let := (polynomialBase L N hN).toAlgebra
  let : FiniteDimensional L⟮j L⟯ (towerField L N hN) :=
    IntermediateField.adjoin.finiteDimensional (jN_integral L N hN)
  have : FunctionField L (field L N hN) := by
    apply Module.Finite.of_equiv_equiv (coord L).symm.toRingEquiv (twoGeneratorsEquiv L N hN)
    apply RingHom.ext
    intro u
    change twoGeneratorsEquiv L N hN (algebraMap L⟮j L⟯ (towerField L N hN) (coord L ((coord L).symm u))) = _
    rw [(coord L).apply_symm_apply]
    rfl
  exact ⟨IsScalarTower.of_algebraMap_eq' rfl,inferInstance,inferInstance⟩

local instance ratAlg (N : ℕ) (hN : N ≠ 0) : Algebra (RatFunc L) (field L N hN) :=
  (rationalBase L N hN).toAlgebra
local instance polyAlg (N : ℕ) (hN : N ≠ 0) : Algebra L[X] (field L N hN) :=
  (polynomialBase L N hN).toAlgebra
local instance scalarTower (N : ℕ) (hN : N ≠ 0) : IsScalarTower L[X] (RatFunc L) (field L N hN) :=
  (functionField L N hN).1
local instance finiteField (N : ℕ) (hN : N ≠ 0) : FunctionField L (field L N hN) :=
  (functionField L N hN).2.1
local instance separable (N : ℕ) (hN : N ≠ 0) : Algebra.IsSeparable (RatFunc L) (field L N hN) :=
  (functionField L N hN).2.2

/-- The coordinate ring of the normalization of the affine j-line, in a
single function field for the given coefficient field and level. -/
abbrev affineRing (N : ℕ) (hN : N ≠ 0) := FunctionField.ringOfIntegers L (field L N hN)

end Global

section Disc

attribute [local instance] ratAlg polyAlg scalarTower finiteField separable

open Filter IsDedekindDomain

variable (p : ℕ) [Fact p.Prime] (L : Type*) [NontriviallyNormedField L]
  [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [CharZero L]

private theorem coordinate_germ (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    (LevelBaseChange.realization p L N hN β hb (polynomialBase L N hN X)).val =
      ((TateJ.j : L → L) : Germ (𝓝[≠] β) L) := by
  have e : polynomialBase L N hN X =
      ⟨j L,IntermediateField.subset_adjoin _ _ (by simp)⟩ := Subtype.ext (polynomialBase_X L N hN)
  rw [e,LevelBaseChange.realization_j,PadicDisc.integralGerm_j]

private theorem constant_germ (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) (c : L) :
    (LevelBaseChange.realization p L N hN β hb (polynomialBase L N hN (C c))).val =
      ((fun _ : L ↦ c) : Germ (𝓝[≠] β) L) := by
  rw [polynomialBase_C, AlgHom.commutes]
  rfl

/-- Every nonzero disk parameter has a unique center on the very same
affine normalization, with exact equality of normalized valuations. -/
theorem unique_center (N : ℕ) (hN : N ≠ 0) (β : L) (nb : β ≠ 0) (hb : ‖β‖ < 1) :
    ∃! v : HeightOneSpectrum (affineRing L N hN),
      (DiscCenter.germValuation β).comap (LevelBaseChange.realization p L N hN β hb).toRingHom =
        v.valuation (field L N hN) := by
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  exact DiscCenter.center_of_tate_germs (field L N hN) β nb hb (LevelBaseChange.realization p L N hN β hb).toRingHom
    (constant_germ p L N hN β hb) (coordinate_germ p L N hN β hb)

/-- Divisibility of a single global open divisor implies the order condition
on its actual germs at all nonzero points of the Tate disk. -/
theorem disc_order_dvd (N : ℕ) (hN : N ≠ 0) (n : ℕ) (x : field L N hN)
    (divisor : ∀ v : HeightOneSpectrum (affineRing L N hN),
      (n : ℤ) ∣ - log (v.valuation (field L N hN) x))
    (β : L) (nb : β ≠ 0) (hb : ‖β‖ < 1) (F : L → L) (hF : MeromorphicAt F β)
    (rep : LevelBaseChange.realization p L N hN β hb x = DiscCenter.germOf β F hF) :
    (n : ℤ) ∣ (meromorphicOrderAt F β).untop₀ := by
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  exact DiscCenter.disc_order_dvd (field L N hN) β nb hb (LevelBaseChange.realization p L N hN β hb).toRingHom
    (constant_germ p L N hN β hb) (coordinate_germ p L N hN β hb) x F hF rep n divisor

/-- The multiplicative valuation statement before choosing a germ representative. -/
theorem germ_order_dvd (N : ℕ) (hN : N ≠ 0) (n : ℕ) (x : field L N hN)
    (divisor : ∀ v : HeightOneSpectrum (affineRing L N hN),
      (n : ℤ) ∣ - log (v.valuation (field L N hN) x))
    (β : L) (nb : β ≠ 0) (hb : ‖β‖ < 1) :
    (n : ℤ) ∣ - log (DiscCenter.germValuation β (LevelBaseChange.realization p L N hN β hb x)) := by
  obtain ⟨v,hv,_⟩ := unique_center p L N hN β nb hb
  have eqn := DFunLike.congr_fun hv x
  change DiscCenter.germValuation β (LevelBaseChange.realization p L N hN β hb x) =
    v.valuation (field L N hN) x at eqn
  exact eqn ▸ divisor v

/-- The global divisor condition for an arithmetic Fourier fraction gives
exactly the disk-order hypothesis for local Weierstrass factorization. -/
theorem integral_germ_order_dvd (N : ℕ) (hN : N ≠ 0) (n : ℕ) (x : IntegralFourier.K)
    (hx : JFourier.asLaurent L x ∈ JFourier.generatedField L N hN)
    (divisor : ∀ v : HeightOneSpectrum (affineRing L N hN),
      (n : ℤ) ∣ - log (v.valuation (field L N hN) ⟨JFourier.asLaurent L x,hx⟩))
    (β : L) (nb : β ≠ 0) (hb : ‖β‖ < 1) :
    (n : ℤ) ∣ - log (DiscCenter.germValuation β (PadicDisc.integralGerm p L β hb x)) := by
  rw [← LevelBaseChange.realization_fraction p L N hN β hb x hx]
  exact germ_order_dvd p L N hN n _ divisor β nb hb

end Disc
end OggCES.J0.GlobalTate
