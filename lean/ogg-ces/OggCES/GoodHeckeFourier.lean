import OggCES.GoodFourierBranches
import OggCES.FourierCorrespondences

/-! The good-prime geometric correspondence acts on p-adic Fourier
fractions by the translated norm times q ↦ qʳ. -/

section
noncomputable section

namespace OggCES.J0.GoodFourier

open Function HeckeBranches BadHecke Weierstrass

variable {p r N : ℕ} [Fact p.Prime] [Fact r.Prime] (hn : 0 < N)

local notation "hp" => (Fact.out (p := r.Prime))
local notation "hb" => (level_pos r hn)
local notation "A" => GlobalTate.field ℚ N hn.ne'
local notation "B" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

theorem norm_value (u : IntegralFourier.Functions N) :
    letI := (forget (r:=r) hn).toAlgebra
    FourierDivisor.function hn.ne' (AffineHecke.onFunctions N r hn.ne' (hp).ne_zero u).toMul.val =
      Algebra.norm A (dilate (r:=r) hn (FourierDivisor.function hn.ne' u.toMul.val)) := by
  let := (forget (r:=r) hn).toAlgebra
  rw [show dilate (r:=r) hn (FourierDivisor.function hn.ne' u.toMul.val) = _ from
    Degeneracy.inclusion_function hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N)) u.toMul.val]
  change (Degeneracy.fourierEquiv hn.ne') ((Degeneracy.fourierEquiv hn.ne').symm _) = _
  exact RingEquiv.apply_symm_apply _ _

set_option maxHeartbeats 800000 in
private theorem series_norm_product {E : Type*} [Field E] (embed : ℤ_[p] →+* E)
    (inj : Injective embed) [NeZero N] (cop : r.Coprime N) {ζ : E} (hζ : IsPrimitiveRoot ζ r)
    (y : B) :
    letI := (forget (r:=r) hn).toAlgebra
    base embed inj hn (r:=r) (Algebra.norm A y) = ∏ i : Option (Fin r), branch embed inj hn cop hζ i y := by
  let := (forget (r:=r) hn).toAlgebra
  let : FiniteDimensional A B := (Forgetful.finite_separable hn.ne' (hb).ne' (dvd_mul_left N r)).1
  let : Algebra.IsSeparable A B := (Forgetful.finite_separable hn.ne' (hb).ne' (dvd_mul_left N r)).2
  have cards : Fintype.card (Option (Fin r)) = r + 1 := by simp
  have size : Fintype.card (Option (Fin r)) = Module.finrank A B :=
    cards.trans (ModularEquation.relative_field_degree hn cop).symm
  exact norm_product (K:=A) (L:=B) (base embed inj hn (r:=r)) (branch embed inj hn cop hζ)
    (restrict_good embed inj hn cop hζ) (branch_injective embed inj hn cop hζ) size y

private theorem fourier_translation {E : Type*} [Field E] (embed : ℤ_[p] →+* E)
    (inj : Injective embed) [NeZero N] (cop : r.Coprime N) {ζ : E} (hζ : IsPrimitiveRoot ζ r)
    (u : IntegralFourier.Functions N) :
    let z (v : IntegralFourier.Functions N) := ((IntegralFourier.padic p) (IntegralFourier.fourier N v)).toMul
    translateFrac embed inj 1 one_ne_zero (expandFrac p r (hp).ne_zero
      (z (AffineHecke.onFunctions N r hn.ne' (hp).ne_zero u)).val) =
      (∏ j ∈ Finset.range r, translateFrac embed inj (ζ^j) (pow_ne_zero _ (hζ.isUnit (hp).ne_zero).ne_zero) (z u).val) *
        translateFrac embed inj 1 one_ne_zero (expandFrac p r (hp).ne_zero (expandFrac p r (hp).ne_zero (z u).val)) := by
  let z (v : IntegralFourier.Functions N) := ((IntegralFourier.padic p) (IntegralFourier.fourier N v)).toMul
  let x (v : IntegralFourier.Functions N) := FourierDivisor.function hn.ne' v.toMul.val
  have sx (v : IntegralFourier.Functions N) : sourceMap hn (x v) = v.toMul.val.val := source_fourier hn _
  have atBase (v : IntegralFourier.Functions N) :
      translateFrac embed inj 1 one_ne_zero (expandFrac p r (hp).ne_zero (z v).val) = base embed inj hn (r:=r) (x v) := by
    change _ = rotation embed inj 1 one_ne_zero (IntegralFourier.substitute r (hp).ne_zero (sourceMap hn (x v)))
    rw [sx]
    exact (rotation_dilation embed inj 1 one_ne_zero (one_pow r) _).symm
  let := (forget (r:=r) hn).toAlgebra
  let y := dilate (r:=r) hn (x u)
  have norm : x (AffineHecke.onFunctions N r hn.ne' (hp).ne_zero u) = Algebra.norm A y := norm_value hn u
  change translateFrac embed inj 1 one_ne_zero (expandFrac p r (hp).ne_zero (z _).val) = _
  rw [atBase, norm, series_norm_product hn embed inj cop hζ, Fintype.prod_option, mul_comm]
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range (fun k ↦ translateFrac embed inj (ζ^k) _ _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [show branch embed inj hn cop hζ (some i) y = _ from after_dilate embed inj hn cop hζ i (x u),sx]
    rfl
  · rw [show branch embed inj hn cop hζ none y = _ from last_after_dilate embed inj hn cop hζ (x u),sx,
      ← IntegralFourier.substitute_mul r r (hp).ne_zero (hp).ne_zero]
    exact (rotation_dilation embed inj 1 one_ne_zero (one_pow r) _).trans
      (congrArg (fun f ↦ translateFrac embed inj 1 one_ne_zero (expandFrac p r (hp).ne_zero f))
        (IntegralFourier.specialize_substitute p r (hp).ne_zero _))

set_option maxHeartbeats 800000 in
/-- Fourier expansion of the actual Hecke push-pull at a good prime on X₀(N).
The diamond operator in this formula is trivial at Γ₀ level. -/
theorem fourier_hecke [NeZero N] (cop : r.Coprime N) (u : IntegralFourier.Functions N) :
    ((IntegralFourier.padic p) (IntegralFourier.fourier N (AffineHecke.onFunctions N r hn.ne' (hp).ne_zero u))).toMul =
      heckeFrac r (hp) ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul
        ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul := by
  let C := FractionRing ℤ_[p]
  let E := AlgebraicClosure C
  let embed := (algebraMap C E).comp (algebraMap ℤ_[p] C)
  have inj : Injective embed := (algebraMap C E).injective.comp (IsFractionRing.injective _ _)
  let : NeZero (r : C) := ⟨Nat.cast_ne_zero.mpr (hp).ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E r
  apply Units.ext
  apply (expandFrac p r (hp).ne_zero).injective
  apply (translateFrac embed inj 1 one_ne_zero).injective
  rw [heckeFrac_translation embed inj r (hp) hζ]
  exact fourier_translation hn embed inj cop hζ u

theorem pattern_hecke [NeZero N] (cop : r.Coprime N) (u : IntegralFourier.Functions N) :
    let f := (IntegralFourier.padic p).comp (IntegralFourier.fourier N)
    ((pattern p).comp f) (AffineHecke.onFunctions N r hn.ne' (hp).ne_zero u) =
      patternU r (((pattern p).comp f) u) + patternB r (((pattern p).comp f) u) :=
  LargePrime.goodPrimePattern _ _ (hp) (fourier_hecke hn cop) u

end OggCES.J0.GoodFourier
