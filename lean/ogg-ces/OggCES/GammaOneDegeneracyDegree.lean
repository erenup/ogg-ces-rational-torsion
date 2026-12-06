import OggCES.GammaOneArithmeticFixed
import OggCES.GammaOneCuspidalGroups
import OggCES.GammaOneGeometricDilation
import OggCES.GammaOnePrimePowerIndex
import Theorems.Thm_AlgebraicCurve_finrankAlong_eq_relfinrank_fieldRange

/-! # Degree of the geometric beta map at a prime dividing the lower level -/

noncomputable section

namespace OggCES.J1.Dilation

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J1.Cuspidal
open scoped MatrixGroups
local notation "C" => AlgebraicClosure ℚ

private theorem geometric_degree_over_j (N : ℕ) [NeZero N] :
    (IntermediateField.adjoin C {jqModC C}).relfinrank (x1FunctionFieldBar N) =
      (Gamma1 N ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index := by
  let F := x1FunctionFieldBar N
  let J := IntermediateField.adjoin C ({geometricJ N} : Set F)
  have rank := IntermediateField.relfinrank_map_map J (⊤ : IntermediateField C F) F.val
  rw [← AlgHom.fieldRange_eq_map, F.fieldRange_val, IntermediateField.relfinrank_top_right] at rank
  have base : J.map F.val = IntermediateField.adjoin C {jqModC C} := by
    rw [show J = IntermediateField.adjoin C ({geometricJ N} : Set F) from rfl,
      IntermediateField.adjoin_map,Set.image_singleton]
    rfl
  rw [base] at rank
  exact rank.trans (finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gamma1_eq_index
    C N (geometricJ N) rfl)

private theorem geometric_level_le {M N : ℕ} (h : M ∣ N) : x1FunctionFieldBar M ≤ x1FunctionFieldBar N := by
  change laurentBaseChange C (x1FunctionField M) ≤ laurentBaseChange C (x1FunctionField N)
  rw [laurentBaseChange,IntermediateField.adjoin_le_iff]
  rintro _ ⟨y,hy,rfl⟩
  exact coeffEmb_mem_laurentBaseChange C ((x1FunctionFieldC_le_of_dvd ℚ h) hy)

private theorem inclusion_rank {M N : ℕ} (h : M ∣ N) :
    finrankAlong C (x1LevelInclBar C h) = (x1FunctionFieldBar M).relfinrank (x1FunctionFieldBar N) := by
  rw [x1LevelInclBar_eq_inclusion C h (geometric_level_le h)]
  exact P2MW.S_ModularCurve_finrankAlong_heckeAlphaOneBar.FinrankAlphaHSol.finrankAlong_inclusion
    (geometric_level_le h)

private theorem relative_degree {p M : ℕ} [NeZero M] [NeZero (p*M)] (hp : 0 < p)
    (level : p ∣ M) (large : 3 ≤ M) :
    (x1FunctionFieldBar M).relfinrank (x1FunctionFieldBar (p*M)) = p^2 := by
  let J := IntermediateField.adjoin C {jqModC C}
  let H := Gamma1 M ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))
  have finite : H.FiniteIndex := Subgroup.finiteIndex_of_le (show Gamma1 M ≤ H from le_sup_left)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero finite.index_ne_zero)
  have jlow : J ≤ x1FunctionFieldBar M :=
    IntermediateField.adjoin_simple_le_iff.mpr (geometricJ M).property
  calc
    H.index * (x1FunctionFieldBar M).relfinrank (x1FunctionFieldBar (p*M)) =
        J.relfinrank (x1FunctionFieldBar M) * (x1FunctionFieldBar M).relfinrank (x1FunctionFieldBar (p*M)) :=
      congrArg (fun d ↦ d * (x1FunctionFieldBar M).relfinrank (x1FunctionFieldBar (p*M)))
        (geometric_degree_over_j M).symm
    _ = J.relfinrank (x1FunctionFieldBar (p*M)) :=
      IntermediateField.relfinrank_mul_relfinrank jlow (geometric_level_le (dvd_mul_left M p))
    _ = (Gamma1 (p*M) ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index := geometric_degree_over_j (p*M)
    _ = p^2 * H.index := projective_index_multiply hp level large
    _ = H.index * p^2 := Nat.mul_comm _ _

/-- The beta map between successive arithmetic levels has degree p² after algebraic
base change when p divides the lower level and that level is at least three. -/
theorem degree_prime_substitution {p M : ℕ} [NeZero M] [Fact p.Prime] [NeZero (p*M)]
    (h : M*p ∣ p*M) (level : p ∣ M) (large : 3 ≤ M) :
    finrankAlong C (x1LevelSubstBar C p h) = p^2 :=
  (finrankAlong_prime_substitution C h).trans ((inclusion_rank ((dvd_mul_right M p).trans h)).trans
    (relative_degree (Fact.out : p.Prime).pos level large))

end OggCES.J1.Dilation

