import OggCES.CubicDeepEtaUnit

/-! # The simple pole of the eta correction at infinity -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier FourierDivisor PowerSeries OggCES.CDT.WeakFields TraceCongruence

/-- A width-three expansion with unit leading term and a simple pole has Puiseux order −1/3. -/
theorem width_three_generator_order {F : UpperHalfPlane → ℂ} (E : WidthThreeExpansion F)
    (modular : IsCongruenceMeromorphicFunction F) : (E.generator modular).value.val.order = -1/3 := by
  let tp : 0 < 3 := by decide
  let S := E.series.map (Int.castRingHom ℂ)
  have c : S.coeff 0 = 1 := by
    change (E.series.map (Int.castRingHom ℂ)).coeff 0 = 1
    rw [← E.taylor]
    simpa [taylorAtZero] using E.at_zero
  let Z := laurentAt tp (PadicDisc.pack (-1) S)
  have showZ : (E.generator modular).value.val = Z := by
    let Q := (algebraMap _ K (X : PowerSeries ℤ))^(-1 : ℤ) * algebraMap _ K E.series
    change embedAt tp (specialize ℂ Q) = laurentAt tp (PadicDisc.pack (-1) S)
    rw [← laurentAt_classical, show specialize ℂ Q = laurent (-1) 1 S by simp [Q,S,laurent], classicalLaurent_germ]
    simp
  rw [showZ]
  have lead : Z.coeff (-1/3) ≠ 0 := by
    change (laurentAt tp _).coeff (((-1 : ℤ) : ℚ)/(3 : ℕ)) ≠ 0
    rw [laurentAt_coeff_at]
    simp [PadicDisc.pack, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, c]
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero lead) ?_
  rw [HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero lead)]
  intro q low
  by_cases lattice : ∃ i : ℤ, (i : ℚ)/3 = q
  · obtain ⟨i,rfl⟩ := lattice
    have hi : i < -1 := by exact_mod_cast (show (i : ℚ) < -1 by linarith only [low])
    change (laurentAt tp _).coeff ((i : ℚ)/(3 : ℕ)) = 0
    rw [laurentAt_coeff_at]
    simp [PadicDisc.pack, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, show ¬ 0 ≤ i+1 by omega]
  · exact laurentAt_coeff_off tp _ (by simpa using lattice)

/-- At level 3M with 9 ∣ M, the rational eta unit (η(3z)/η(9z))⁴ has order −1
at infinity, in addition to having trivial translation character. -/
theorem deep_eta_correction {M : ℕ} (mp : 0 < M) (nine : 9 ∣ M) :
    let tp : 0 < 3 := by decide
    let np := Nat.mul_pos tp mp
    ∃ v : Functions (3*M), openDivisor np.ne' v = 0 ∧
      fieldEmbedding (3*M) v.toMul.val = towerMultiply tp etaGenerator.value ∧
      cuspOrder v = -1 ∧ IsTranslationCharacter M (ParabolicNorm.dividedUnit tp v).val 1 := by
  let tp : 0 < 3 := by decide
  obtain ⟨v, dv, ev, _, char⟩ := deep_eta_unit mp nine
  refine ⟨v,dv,ev,?_,char⟩
  let e := fieldEmbedding (3*M) v.toMul.val
  have back : towerDivide tp e = etaGenerator.value := by
    change towerDivide tp (fieldEmbedding (3*M) _) = _
    rw [ev, towerDivide_multiply]
  have no : e ≠ 0 := (map_ne_zero _).mpr v.toMul.ne_zero
  have ord := divide_order tp e no
  rw [back, show etaGenerator.value.val.order = -1/3 from
    width_three_generator_order etaQuotient_expansion etaQuotient_modular] at ord
  change -1/3 = (fieldEmbedding (3*M) v.toMul.val).val.order / 3 at ord
  rw [embedding_order] at ord
  exact_mod_cast (show (cuspOrder v : ℚ) = -1 by linarith only [ord])

end OggCES.J0.CubicDescent

