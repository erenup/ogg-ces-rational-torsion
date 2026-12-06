import OggCES.CubicTranslationCharacter
import OggCES.TowerMultiplyCoordinate
import OggCES.CubicRationalFactors

/-! # Trivial translation characters of rational cubes and of u_c -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier ModularGroup
open scoped MatrixGroups

theorem character_of_period_one (M : ℕ) {x : tower} (nx : x≠0) (period : modularGroupAction T x = x) :
    IsTranslationCharacter M x 1 := by
  refine ⟨1,by rw [period,div_self nx,one_pow],?_⟩
  intro g
  simp

theorem character_rational_cube {M : ℕ} (three : 3 ∣ M) (h : Functions (3*M)) :
    IsTranslationCharacter M (towerDivide (by decide : 0<3) (fieldEmbedding (3*M) (h.toMul.val^3))) 1 := by
  let rp : 0<3 := by decide
  let y := towerDivide rp (fieldEmbedding (3*M) h.toMul.val)
  have fixed := towerDivide_mem_descent rp (rationalFixedEmbedding (3*M) h.toMul.val).property
  have law : Multiplier _ y (1 : descentSubgroup M 3 →* MuThree) := by
    intro g
    rw [(fixed_iff_action y).mp fixed g]
    simp
  rw [map_pow,map_pow]
  simpa using character_of_cube three law

/-- Every rational function pulled back by z ↦ 3z has trivial c_T. -/
theorem character_rational_dilation {M : ℕ} (x : jField M) (nx : x ≠ 0) :
    IsTranslationCharacter M (towerDivide (by decide : 0<3)
      (fieldEmbedding (3*M) (degeneracy (by decide : 3≠0) (dvd_refl (3*M)) x))) 1 := by
  let rp : 0<3 := by decide
  have e : towerDivide rp (fieldEmbedding (3*M) (degeneracy rp.ne' (dvd_refl (3*M)) x)) =
    fieldEmbedding M x := divide_degeneracy rp _ _
  rw [e]
  exact character_of_period_one M ((map_ne_zero _).mpr nx)
    ((fixed_iff_action _).mp (rationalFixedEmbedding M x).property (translation M))

/-- In particular c_T(u_c)=0 in the additive convention of the paper. -/
theorem character_dilated_eta {M s : ℕ} (sp : 0<s) (ds : 3 ∣ s) (lev : s*3 ∣ 3*M) :
    IsTranslationCharacter M (towerDivide (by decide : 0<3) (fieldEmbedding (3*M) (dilatedEtaCube sp lev))) 1 := by
  obtain ⟨k,rfl⟩ := ds
  have kp : 0<k := Nat.pos_of_mul_pos_left sp
  have dk : k*3 ∣ M := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (by simpa [Nat.mul_assoc] using lev)
  let x := dilatedEtaCube kp dk
  have nx : x ≠ 0 := by
    apply (map_ne_zero (fieldEmbedding M)).mp
    change fieldEmbedding M (dilatedEtaCube kp dk) ≠ 0
    rw [embedding_dilatedEtaCube]
    exact pow_ne_zero _ ((map_ne_zero _).mpr etaGenerator_ne_zero)
  have eqn : dilatedEtaCube sp lev = degeneracy (by decide : 3≠0) (dvd_refl (3*M)) x := by
    apply Subtype.ext
    exact (substitute_mul 3 k (by decide) kp.ne' etaCubeThree.val).symm
  rw [eqn]
  exact character_rational_dilation x nx

end OggCES.J0.CubicDescent
