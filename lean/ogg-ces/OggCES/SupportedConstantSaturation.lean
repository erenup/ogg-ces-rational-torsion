import OggCES.SupportedCoefficientField

/-! Adjoin the constants of a common coefficient number field to the
actual layer while preserving its principal level and its two actions. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup
open scoped MatrixGroups

def orbitConstantHom : algebraicConstants →+* orbitTower where
  toFun := orbitConstant
  map_zero' := Subtype.ext (map_zero (HahnSeries.C : ℂ →+* PuiseuxAmbient))
  map_one' := Subtype.ext (map_one (HahnSeries.C : ℂ →+* PuiseuxAmbient))
  map_add' _ _ := Subtype.ext (map_add (HahnSeries.C : ℂ →+* PuiseuxAmbient) _ _)
  map_mul' _ _ := Subtype.ext (map_mul (HahnSeries.C : ℂ →+* PuiseuxAmbient) _ _)

namespace FiniteArithmeticSupport
variable (S : FiniteArithmeticSupport)

private def withOrbit (u : orbitTower) : FiniteArithmeticSupport where
  points := S.points ∪ jointOrbit u
  finite := S.finite.union (jointOrbit_finite u)
  geo g _ h := h.elim (fun e ↦ Or.inl (S.geo g e)) (fun e ↦ Or.inr (slash_mem_jointOrbit e g⁻¹))
  arith σ _ h := h.elim (fun e ↦ Or.inl (S.arith σ e)) (fun e ↦ Or.inr (galois_mem_jointOrbit e σ))

private theorem coefficients_of_points (C : FiniteGaloisIntermediateField ℚ algebraicConstants)
    (bounded : ∀ v ∈ S.points, ∀ j : ℚ, orbitCoefficient v j ∈ C.toIntermediateField)
    (x : S.field) (q : ℚ) : orbitCoefficient x.val q ∈ C.toIntermediateField := by
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
  let _ : IsGalois C.toIntermediateField algebraicConstants :=
    IsGalois.tower_top_of_isGalois ℚ C.toIntermediateField algebraicConstants
  suffices h : orbitCoefficient x.val q ∈ Set.range (algebraMap C algebraicConstants) by
    obtain ⟨v, e⟩ := h
    exact e ▸ v.property
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C) _).mpr
  intro σ
  let τ := σ.restrictScalars ℚ
  have eqn : Set.EqOn (orbitGalois τ).toRingHom (RingHom.id orbitTower) S.points := by
    intro v hv
    apply Subtype.ext
    apply HahnSeries.ext
    funext j
    exact congrArg Subtype.val ((orbitGalois_coeff τ v j).trans
      (σ.commutes (⟨_, bounded v hv j⟩ : C)))
  have fix : orbitGalois τ x.val = x.val := RingHom.eqOn_field_closure eqn x.property
  exact (orbitGalois_coeff τ x.val q).symm.trans (congrArg (fun t ↦ orbitCoefficient t q) fix)

private theorem constant_coeff_in (C : FiniteGaloisIntermediateField ℚ algebraicConstants)
    (b : C) (q : ℚ) : orbitCoefficient (orbitConstant b.val) q ∈ C.toIntermediateField := by
  classical
  by_cases h : q = 0
  · subst q
    have e : orbitCoefficient (orbitConstant b.val) 0 = b.val := by
      apply Subtype.ext
      change (HahnSeries.C (b.val : ℂ) : PuiseuxAmbient).coeff 0 = (b.val : ℂ)
      simp
    rw [e]
    exact b.property
  · have e : orbitCoefficient (orbitConstant b.val) q = 0 := by
      apply Subtype.ext
      change (HahnSeries.C (b.val : ℂ) : PuiseuxAmbient).coeff q = 0
      simp [HahnSeries.C, h]
    rw [e]
    exact C.toIntermediateField.zero_mem

private theorem joint_constants (C : FiniteGaloisIntermediateField ℚ algebraicConstants)
    (c : C) {v : orbitTower} (hv : v ∈ jointOrbit (orbitConstant c.val)) :
    ∃ b : C, orbitConstant b.val = v := by
  let _ : IsGalois ℚ C.toIntermediateField := C.isGalois
  obtain ⟨σ, g, rfl⟩ := hv
  refine ⟨σ.restrictNormal C c, ?_⟩
  have e := (σ.restrictNormal_commutes C c).symm
  change σ c.val = ((σ.restrictNormal C c : C) : algebraicConstants) at e
  change _ = orbitRightSlash g (orbitGalois σ (orbitConstant c.val))
  rw [orbitGalois_constant, ← e]
  have z := orbitGeometric_constant g⁻¹ (σ c.val)
  change orbitRightSlash (g⁻¹)⁻¹ (orbitConstant _) = _ at z
  simpa only [inv_inv] using z.symm

private theorem level_constant (m : ℕ+) (b : algebraicConstants) :
    orbitIntoTower (orbitConstant b) ∈ principalFixed m := by
  have e : orbitIntoTower (orbitConstant b) = (constantGenerator b).value :=
    Subtype.ext (constantGenerator_val _).symm
  rw [e]
  exact fun g _ ↦ constant_mem_levelOne b g trivial

private theorem closure_union_maps {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (P Q : Set K) (T : Subfield L)
    (old : ∀ z : Subfield.closure P, f z.val ∈ T)
    (new : ∀ v ∈ Q, f v ∈ T) : ∀ z : Subfield.closure (P ∪ Q), f z.val ∈ T := by
  have inc : Subfield.closure (P ∪ Q) ≤ T.comap f := by
    apply Subfield.closure_le.mpr
    rintro v (hv | hv)
    · exact old ⟨_, Subfield.subset_closure hv⟩
    · exact new v hv
  exact fun z ↦ inc z.property

private theorem withOrbit_level (u : orbitTower) (m : ℕ+)
    (old : ∀ z : S.field, orbitIntoTower z.val ∈ principalFixed m)
    (new : ∀ v ∈ jointOrbit u, orbitIntoTower v ∈ principalFixed m) :
    ∀ z : (S.withOrbit u).field, orbitIntoTower z.val ∈ principalFixed m := by
  exact closure_union_maps orbitIntoTower S.points (jointOrbit u) (principalFixed m) old new

private theorem primitive_image {F K : Type*} [Field F] [CharZero F] [Field K]
    (f : F →+* K) (T : Subfield K) (c : F) (gen : IntermediateField.adjoin ℚ {c} = ⊤)
    (hc : f c ∈ T) (b : F) : f b ∈ T := by
  have inc : (IntermediateField.adjoin ℚ {c}).toSubfield ≤ T.comap f := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a,rfl⟩
      exact SubfieldClass.ratCast_mem (T.comap f) a
    · rintro _ (rfl : _ = c)
      exact hc
  apply inc
  change b ∈ IntermediateField.adjoin ℚ {c}
  rw [gen]
  trivial

theorem constant_saturation (m : ℕ+) (level : ∀ z : S.field, orbitIntoTower z.val ∈ principalFixed m)
    (extra : Finset algebraicConstants) :
    ∃ (S' : FiniteArithmeticSupport) (C : FiniteGaloisIntermediateField ℚ algebraicConstants),
      S.points ⊆ S'.points ∧ (∀ z : S'.field, orbitIntoTower z.val ∈ principalFixed m) ∧
      (∀ a ∈ extra, a ∈ C.toIntermediateField) ∧ (∀ c : C, orbitConstant c.val ∈ S'.field) ∧
      ∀ x : S'.field, ∀ q : ℚ, orbitCoefficient x.val q ∈ C.toIntermediateField := by
  classical
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
  obtain ⟨C,inC,coeff⟩ := S.common_coefficient_field extra
  let _ : IsGalois ℚ C.toIntermediateField := C.isGalois
  obtain ⟨c,gen⟩ := Field.exists_primitive_element ℚ C
  let u := orbitConstant c.val
  let S' := S.withOrbit u
  have con {v : orbitTower} (hv : v ∈ jointOrbit u) := joint_constants C c hv
  refine ⟨S',C,fun _ h ↦ Or.inl h,?_,inC,?_,?_⟩
  · apply S.withOrbit_level u m level
    intro v hv
    obtain ⟨b, rfl⟩ := con hv
    exact level_constant m b.val
  · let i : C →+* orbitTower := orbitConstantHom.comp (algebraMap C algebraicConstants)
    have hc : orbitConstant c.val ∈ S'.field :=
      Subfield.subset_closure (Or.inr (self_mem_jointOrbit u))
    exact primitive_image i S'.field c gen hc
  · apply S'.coefficients_of_points C
    rintro v (h|h) j
    · exact coeff v h j
    · obtain ⟨b, rfl⟩ := con h
      exact constant_coeff_in C b j

end FiniteArithmeticSupport
end OggCES.J0.CongruenceFourier
