module
public import OggCES.CDTLambdaMarkedTwo
public import OggCES.GammaZeroRationalFixed

/-! Over the rationals the level-two Fourier function field is generated
by the marked two-torsion parameter t. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate
open CongruenceSubgroup CongruenceFourier TraceCongruence PowerSeries

private theorem lambda_ne_zero_tower : lambdaGenerator.value ≠ 0 := by
  intro e
  have bad : ModularGroup.T ∉ Gamma 2 := by rw [Gamma_mem]; decide
  exact bad ((lambda_tower_fixed_iff ModularGroup.T).mp (by simp [e]))

private theorem lambda_not_one : lambdaGenerator.value ≠ 1 := by
  intro e
  have bad : ModularGroup.T ∉ Gamma 2 := by rw [Gamma_mem]; decide
  exact bad ((lambda_tower_fixed_iff ModularGroup.T).mp (by simp [e]))

theorem j_markedTwo : jValue = 256*(markedTwoValue-3)^3/(markedTwoValue-4) := by
  let x := lambdaGenerator.value
  have n : 1-x ≠ 0 := sub_ne_zero.mpr lambda_not_one.symm
  have diff : markedTwoValue-4 = x^2/(1-x) := by
    change (2-x)^2/(1-x)-4=x^2/(1-x)
    field_simp
    ring
  have d : x ≠ 0 := lambda_ne_zero_tower
  rw [jValue_lambda,diff]
  change 256*(1-x+x^2)^3/(x^2*(1-x)^2) = 256*((2-x)^2/(1-x)-3)^3/(x^2/(1-x))
  field_simp
  ring

theorem markedTwo_geometric_field :
    (slashFixed (Gamma0 2)).map tower.subtype =
      Subfield.closure ((Set.range fun c : algebraicConstants ↦ (HahnSeries.C (c:ℂ) : PuiseuxAmbient)) ∪
        {markedTwoValue.val}) := by
  let C : Set PuiseuxAmbient := Set.range fun c : algebraicConstants ↦ HahnSeries.C (c:ℂ)
  let x := markedTwoValue.val
  let K := Subfield.closure (C ∪ {x})
  have hx : x ∈ K := Subfield.subset_closure (Or.inr rfl)
  have hj : jValue.val ∈ K := by
    rw [j_markedTwo]
    change (256:PuiseuxAmbient)*(x-3)^3/(x-4) ∈ K
    exact K.div_mem (K.mul_mem ((256:K).property) (K.pow_mem (K.sub_mem hx ((3:K).property)) _)) (K.sub_mem hx ((4:K).property))
  rw [gamma_zero_two_fixed_field,RingHom.map_field_closure,Set.image_union,Set.image_singleton]
  change Subfield.closure (((slashFixed ⊤).map tower.subtype : Set _) ∪ {x}) = K
  rw [levelOne_fixed_field,algebraicJField]
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro t (ht | rfl)
    · apply (show Subfield.closure (C ∪ {jValue.val}) ≤ K from Subfield.closure_le.mpr ?_) ht
      rintro _ (hc | rfl)
      · exact Subfield.subset_closure (Or.inl hc)
      · exact hj
    · exact hx
  · apply Subfield.closure_le.mpr
    rintro t (hc|rfl)
    · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hc)))
    · exact Subfield.subset_closure (Or.inr rfl)

theorem lambda_series_fixed (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ lambdaGenerator.value.val = lambdaGenerator.value.val := by
  let E : PowerSeries ℤ := EulerRoot.product (fun i ↦ etaExponent 4 exponents (i+1))
  let S : PowerSeries ℤ := X*(C 16*E)
  have eqn : lambdaGenerator.value.val = seriesAt (w:=2) (by decide) (S.map (Int.castRingHom ℂ)) := by
    change embedAt _ (laurent 1 16 (taylorAtZero (etaUnitAtZero 4 exponents))) = _
    simp only [laurent,zpow_one,map_mul,embed_series,taylor_etaUnitAtZero_eq_eulerProduct]
    simp only [S,E,map_mul,map_X,map_C,Int.coe_castRingHom,Int.cast_ofNat]
    rfl
  rw [eqn]
  ext i
  change σ ((seriesAt _ _).coeff i) = _
  by_cases hi : ∃ n : ℕ, (n:ℚ)/2 = i
  · obtain ⟨n,rfl⟩ := hi
    simp only [show (2:ℚ)=((2:ℕ):ℚ) by norm_num,series_coeff,coeff_map,Int.coe_castRingHom,map_intCast]
  · have no : ∀ n : ℕ, (n:ℚ)/2 ≠ i := by simpa using hi
    rw [series_coeff_zero _ _ _ no,map_zero]

theorem markedTwo_rational_point :
    ∃ t : IntegralFourier.jField 2, (rationalFixedEmbedding 2 t).val = markedTwoValue := by
  apply (gammaZero_rational_fixed (by decide : 0 < 2) _).1
  refine ⟨fun g hg ↦ (markedTwo_tower_fixed_iff g).2 hg,fun σ ↦ ?_⟩
  change coefficientEquiv _ ((2-lambdaGenerator.value.val)^2/(1-lambdaGenerator.value.val)) = _
  rw [map_div₀,map_pow,map_sub,map_ofNat,lambda_series_fixed,map_sub,map_one,lambda_series_fixed]
  rfl

theorem markedTwo_rational_field :
    ∃ t : IntegralFourier.jField 2, (rationalFixedEmbedding 2 t).val = markedTwoValue ∧
      IntegralFourier.jField 2 = Subfield.closure {t.val} := by
  obtain ⟨t,ht⟩ := markedTwo_rational_point
  refine ⟨t,ht,le_antisymm ?_ (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr t.property))⟩
  intro f hf
  let u : IntegralFourier.jField 2 := ⟨f,hf⟩
  let : Algebra ℂ (LaurentSeries ℂ) := HahnSeries.powerSeriesAlgebra ℤ ℂ
  let : Algebra ℚ (LaurentSeries ℚ) := HahnSeries.powerSeriesAlgebra ℤ ℚ
  let : CharZero (LaurentSeries ℚ) := charZero_of_injective_ringHom (f := (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) HahnSeries.C_injective
  let K := IntermediateField.adjoin ℂ {JFourier.asLaurent ℂ t.val}
  have eqt : laurentAt one_pos (JFourier.asLaurent ℂ t.val) = markedTwoValue.val :=
    (rationalFixedEmbedding_val 2 t).symm.trans (congrArg Subtype.val ht)
  have inc : Subfield.closure ((Set.range fun c : algebraicConstants ↦ (HahnSeries.C (c:ℂ):PuiseuxAmbient)) ∪
      {markedTwoValue.val}) ≤ K.toSubfield.map (laurentAt one_pos) := by
    apply Subfield.closure_le.mpr
    rintro y (⟨c,rfl⟩|rfl)
    · refine ⟨HahnSeries.C (c:ℂ),?_,laurentAt_C one_pos _⟩
      exact (LaurentSeries.algebraMap_apply ℂ (c:ℂ)) ▸ K.algebraMap_mem (c:ℂ)
    · exact ⟨_,IntermediateField.subset_adjoin _ _ rfl,eqt⟩
  have geom : (rationalFixedEmbedding 2 u).val.val ∈ (slashFixed (Gamma0 2)).map tower.subtype :=
    ⟨_,(rationalFixedEmbedding 2 u).property,rfl⟩
  rw [markedTwo_geometric_field,rationalFixedEmbedding_val] at geom
  obtain ⟨z,hz,ez⟩ := inc geom
  obtain rfl := (laurentAt one_pos).injective ez
  have cm : JFourier.asLaurent ℂ f ∈ IntermediateField.adjoin ℂ {JFourier.asLaurent ℂ t.val} := hz
  have rat : JFourier.asLaurent ℚ f ∈ IntermediateField.adjoin ℚ {JFourier.asLaurent ℚ t.val} := by
    have desc := LaurentDescent.mem_adjoin_iff (x := JFourier.asLaurent ℚ t.val) (y := JFourier.asLaurent ℚ t.val) (f := JFourier.asLaurent ℚ f)
    simp only [JFourier.complexify_asLaurent,Set.insert_eq_of_mem (Set.mem_singleton _)] at desc
    exact desc.mp cm
  let G := Subfield.closure ({t.val} : Set IntegralFourier.K)
  let H := G.map (JFourier.asLaurent ℚ)
  have contains : (IntermediateField.adjoin ℚ {JFourier.asLaurent ℚ t.val}).toSubfield ≤ H := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro y (⟨c,rfl⟩|rfl)
    · rw [Subsingleton.elim (algebraMap ℚ (LaurentSeries ℚ)) (Rat.castHom _)]
      exact SubfieldClass.ratCast_mem H c
    · exact ⟨_,Subfield.subset_closure rfl,rfl⟩
  obtain ⟨z,hz,eqn⟩ := contains rat
  exact (JFourier.asLaurent ℚ).injective eqn ▸ hz

end OggCES.J0.CDTLambdaCoordinate
