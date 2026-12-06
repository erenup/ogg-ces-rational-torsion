import OggCES.CubicMultiplierGenerators
import OggCES.CubicCongruenceElimination
import OggCES.TowerMultiplyCoordinate

/-! # Rational functions occurring in the ternary kernel lemmas -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier

/-- The width-one embedding of the rational modular function field into the full tower. -/
def fieldEmbedding (N : ℕ) : jField N →+* tower :=
  (slashFixed (Gamma0 N)).subtype.comp (rationalFixedEmbedding N)


def rationalJ (N : ℕ) : jField N :=
  ⟨j, by simpa only [substitute_one] using jField_generator (N := N) one_ne_zero (one_dvd N)⟩

theorem embedding_j (N : ℕ) : fieldEmbedding N (rationalJ N) = jValue := by
  apply Subtype.ext
  change embedAt (w := 1) one_pos (specialize ℂ j) =
    embedAt one_pos (specialize ℂ (substitute 1 one_ne_zero j))
  rw [substitute_one]

private theorem exists_eta_cube {N : ℕ} (pos : 0 < N) (lev : 3 ∣ N) :
    ∃ f : jField N, fieldEmbedding N f = etaGenerator.value^3 := by
  apply (gammaZero_rational_fixed pos _).mp
  constructor
  · intro g hg
    have g3 : g ∈ Gamma0 3 := by
      rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
      exact (Int.natCast_dvd_natCast.mpr lev).trans hg
    rw [map_pow,etaGenerator_slash ⟨g,g3⟩,mul_pow,← map_pow,muThree_pow,map_one,one_mul]
  · intro σ
    change coefficientEquiv _ (etaGenerator.value.val^3) = etaGenerator.value.val^3
    rw [map_pow]
    exact congrArg (·^3) (etaQuotient_expansion.fixed_coefficients etaQuotient_modular (complexLift σ).toRingEquiv)

/-- The rational modular unit (η(z)/η(3z))¹² at any positive level divisible by three. -/
def rationalEtaCube {N : ℕ} (pos : 0 < N) (lev : 3 ∣ N) : jField N :=
  (exists_eta_cube pos lev).choose

theorem embedding_etaCube {N : ℕ} (pos : 0 < N) (lev : 3 ∣ N) :
    fieldEmbedding N (rationalEtaCube pos lev) = etaGenerator.value^3 :=
  (exists_eta_cube pos lev).choose_spec

def etaCubeThree : jField 3 := rationalEtaCube (by decide) dvd_rfl

theorem embedding_etaCubeThree : fieldEmbedding 3 etaCubeThree = etaGenerator.value^3 :=
  embedding_etaCube (by decide) dvd_rfl

def dilatedEtaCube {s N : ℕ} (pos : 0 < s) (lev : s*3 ∣ N) : jField N :=
  degeneracy pos.ne' lev etaCubeThree

theorem embedding_dilatedEtaCube {s N : ℕ} (pos : 0 < s) (lev : s*3 ∣ N) :
    fieldEmbedding N (dilatedEtaCube pos lev) = (towerMultiply pos etaGenerator.value)^3 := by
  change (rationalFixedEmbedding N (degeneracy pos.ne' lev etaCubeThree)).val = _
  rw [← multiply_degeneracy pos lev]
  change towerMultiply pos (fieldEmbedding 3 etaCubeThree) = _
  rw [embedding_etaCubeThree,map_pow]

theorem gammaCube_rational (N : ℕ) : gammaGenerator.value^3 = fieldEmbedding N (rationalJ N) :=
  gammaGenerator_cube.trans (embedding_j N).symm

end OggCES.J0.CubicCharacter
