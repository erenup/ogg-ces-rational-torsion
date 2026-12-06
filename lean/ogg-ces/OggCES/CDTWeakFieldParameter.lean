import OggCES.CDTWeakModularFields
import OggCES.CDTHolonomyFieldDegree

/-! The parameter behind the holonomy bound is the actual integral series
for lambda/16, expressed at each even cusp width. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier CDTLambdaCoordinate PowerSeries

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

def coordinateValue : PuiseuxAmbient := lambdaGenerator.value.val/16

def seriesEmbedding {n : ℕ} (hn : 0 < n) : PowerSeries ℤ →+* PuiseuxAmbient :=
  (seriesAt hn).comp (map (Int.castRingHom ℂ))

theorem coordinate_at_two :
    seriesEmbedding (by decide : 0 < 2) forward = coordinateValue := by
  apply (eq_div_iff (by norm_num : (16 : PuiseuxAmbient) ≠ 0)).mpr
  change seriesAt (by decide : 0 < 2) (forward.map (Int.castRingHom ℂ))*16 =
    embedAt (by decide : 0 < 2) (laurent 1 16 (taylorAtZero (etaUnitAtZero 4 exponents)))
  simp only [forward,laurent,zpow_one,map_mul,embed_series,taylor_etaUnitAtZero_eq_eulerProduct,map_X]
  have c : (C (16:ℂ) : PowerSeries ℂ) = 16 := map_ofNat _ _
  rw [c,map_ofNat]
  ring

theorem coordinate_at_width {N : ℕ} (hn : 0 < N) :
    seriesEmbedding (Nat.mul_pos (by decide : 0 < 2) hn) (expand N hn.ne' forward) = coordinateValue := by
  rw [← coordinate_at_two]
  change seriesAt (Nat.mul_pos (by decide : 0 < 2) hn) (map (Int.castRingHom ℂ) (expand N hn.ne' forward)) = seriesAt (by decide : 0 < 2) _
  rw [map_expand]
  have eqn := embed_change (by decide : 0 < 2) hn (algebraMap (PowerSeries ℂ) Laurent (forward.map (Int.castRingHom ℂ)))
  rw [change_series,embed_series] at eqn
  exact eqn.trans (embed_series (by decide : 0 < 2) _)

theorem coordinate_transcendental : Transcendental ℚ coordinateValue := by
  let : Algebra ℂ PuiseuxAmbient := (HahnSeries.C : ℂ →+* PuiseuxAmbient).toAlgebra
  rintro ⟨P,np,eqn⟩
  have alg : IsAlgebraic ℂ coordinateValue := by
    refine ⟨P.map (algebraMap ℚ ℂ),?_,?_⟩
    · exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 np
    · rw [Polynomial.aeval_def,Polynomial.eval₂_map,Subsingleton.elim ((algebraMap ℂ PuiseuxAmbient).comp (algebraMap ℚ ℂ)) (algebraMap ℚ PuiseuxAmbient)]
      exact eqn
  let A := IntermediateField.adjoin ℂ {coordinateValue}
  let : FiniteDimensional ℂ A := IntermediateField.adjoin.finiteDimensional alg.isIntegral
  have bot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
  have m : coordinateValue ∈ A := IntermediateField.subset_adjoin _ _ rfl
  rw [bot] at m
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp m
  change HahnSeries.C c = coordinateValue at hc
  have ce := congrArg (fun x : PuiseuxAmbient ↦ x.coeff ((1:ℕ)/((2:ℕ):ℚ))) hc
  rw [← coordinate_at_two] at ce
  change (HahnSeries.C c : PuiseuxAmbient).coeff _ = (seriesAt (by decide : 0<2) (forward.map (Int.castRingHom ℂ))).coeff _ at ce
  rw [HahnSeries.C_apply,HahnSeries.coeff_single_of_ne (by norm_num),series_coeff (by decide : 0<2) _ 1,coeff_map,forward_one,map_one] at ce
  exact zero_ne_one ce

theorem coordinate_adjoin : (IntermediateField.adjoin ℚ {coordinateValue}).toSubfield = base := by
  rw [IntermediateField.adjoin_toSubfield]
  have m : lambdaGenerator.value.val ∈ base := Subfield.subset_closure rfl
  let T := Subfield.closure (Set.range (algebraMap ℚ PuiseuxAmbient) ∪ {coordinateValue})
  have lt : lambdaGenerator.value.val ∈ T := by
    have ct : coordinateValue ∈ T := Subfield.subset_closure (Or.inr rfl)
    have eqn : coordinateValue*16 = lambdaGenerator.value.val := div_mul_cancel₀ _ (by norm_num)
    rw [← eqn]
    exact T.mul_mem ct ((16:T).property)
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro y (⟨q,rfl⟩|rfl)
    · rw [Subsingleton.elim (algebraMap ℚ PuiseuxAmbient) (Rat.castHom _)]
      exact SubfieldClass.ratCast_mem base q
    · exact base.div_mem m ((16:base).property)
  · exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr lt)

attribute [local instance 3000] RatFunc.instAlgebraOfPolynomial in
/-- The Fourier lambda field really is a rational function field, with X
sent to the normalized modular parameter lambda/16. -/
def parameterEquiv : RatFunc ℚ ≃+* base :=
  (RatFunc.algEquivOfTranscendental _ coordinate_transcendental).toRingEquiv.trans
    (RingEquiv.subfieldCongr coordinate_adjoin)

attribute [local instance 3000] RatFunc.instAlgebraOfPolynomial in
theorem parameter_X : (parameterEquiv RatFunc.X).val = coordinateValue := by
  change ((RatFunc.algEquivOfTranscendental _ coordinate_transcendental) RatFunc.X).val = _
  exact RatFunc.algEquivOfTranscendental_X _ _

end OggCES.CDT.WeakFields
