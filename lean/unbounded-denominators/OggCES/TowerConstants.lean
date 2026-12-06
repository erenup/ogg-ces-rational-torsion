module

public import OggCES.PrincipalFixedTower
public import OggCES.BoundedGermCDT

/-! The full arithmetic tower has precisely the algebraic complex constants,
and the modular group acts trivially on this constant field. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open PowerSeries Filter UpperHalfPlane ModularForm TraceCongruence Function
open scoped MatrixGroups Topology

def algebraicHahnInclusion : HahnSeries ℚ (algebraicClosure ℚ ℂ) →+* PuiseuxAmbient where
  toFun x := x.map (algebraicClosure ℚ ℂ).val.toRingHom
  map_mul' _ _ := HahnSeries.map_mul (algebraicClosure ℚ ℂ).val.toRingHom.toNonUnitalRingHom
  map_add' _ _ := HahnSeries.map_add (algebraicClosure ℚ ℂ).val.toRingHom.toAddMonoidHom
  map_zero' := by ext; rfl
  map_one' := by
    ext a
    change ((1 : HahnSeries ℚ (algebraicClosure ℚ ℂ)).coeff a : ℂ) = (1 : PuiseuxAmbient).coeff a
    simp only [HahnSeries.coeff_one]
    split <;> rfl

theorem algebraicHahn_iff {x : PuiseuxAmbient} :
    x ∈ algebraicHahnInclusion.fieldRange ↔ ∀ a, IsAlgebraic ℚ (x.coeff a) := by
  constructor
  · rintro ⟨v,rfl⟩ a
    exact mem_algebraicClosure_iff.mp (v.coeff a).property
  · intro h
    let v : HahnSeries ℚ (algebraicClosure ℚ ℂ) := {
      coeff a := ⟨x.coeff a, mem_algebraicClosure_iff.mpr (h a)⟩
      isPWO_support' := x.isPWO_support.mono fun a ha nz ↦ ha (Subtype.ext nz) }
    exact ⟨v, rfl⟩

private theorem arithmetic_series {w : ℕ} (hw : 0 < w) (S : PowerSeries ℂ)
    (alg : ∀ i, IsAlgebraic ℚ (S.coeff i)) : seriesAt hw S ∈ algebraicHahnInclusion.fieldRange := by
  apply algebraicHahn_iff.mpr
  intro a
  by_cases ha : ∃ n : ℕ, a = n/(w:ℚ)
  · obtain ⟨n, rfl⟩ := ha
    rw [series_coeff]
    exact alg n
  · rw [series_coeff_zero hw S a (fun n h ↦ ha ⟨n,h.symm⟩)]
    exact isAlgebraic_zero

theorem tower_algebraic_coefficients (x : tower) (a : ℚ) : IsAlgebraic ℚ (x.val.coeff a) := by
  have all : tower ≤ algebraicHahnInclusion.fieldRange := by
    apply iSup_le
    intro w
    apply Subfield.map_le_iff_le_comap.mpr
    apply Subfield.closure_le.mpr
    rintro _ ⟨f, _, Y, U, t, c, _, _, _, _, alg, rfl⟩
    change embedAt w.property (laurent t c (taylorAtZero U)) ∈ algebraicHahnInclusion.fieldRange
    rw [laurent, map_mul, map_zpow₀, embed_series, embed_series]
    apply mul_mem
    · apply Subfield.zpow_mem
      apply arithmetic_series
      intro n
      simp only [coeff_X]
      split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
    · exact arithmetic_series _ _ (fun i ↦ by simpa only [coeff_C_mul] using alg i)
  exact algebraicHahn_iff.mp (all x.property) a

def constantGenerator (c : algebraicClosure ℚ ℂ) : TowerGenerator where
  width := 1
  f _ := c
  fourier := algebraMap _ Laurent (C (c:ℂ))
  modular := by
    refine ⟨⟨1, one_pos, fun g _ ↦ ?_⟩, fun _ ↦ MeromorphicAt.const _ _, fun g ↦ ?_⟩
    · ext z; simp [SL_slash_apply]
    · exact ⟨1, one_pos, fun _ ↦ c, MeromorphicAt.const _ _, fun z ↦ by simp [SL_slash_apply]⟩
  represents := by
    refine ⟨fun _ ↦ c, fun _ ↦ 1, 0, c, fun _ ↦ rfl, analyticAt_const, rfl, ?_, ?_, ?_⟩
    · simp
    · intro n
      rw [PadicDisc.taylor_const, coeff_C]
      split
      · simpa using mem_algebraicClosure_iff.mp c.property
      · simpa only [mul_zero] using (isAlgebraic_zero (R := ℚ) (A := ℂ))
    · simp [laurent, PadicDisc.taylor_const]

theorem seriesAt_constant {w : ℕ} (hw : 0 < w) (c : ℂ) :
    seriesAt hw (C c) = HahnSeries.C c := by
  ext a
  by_cases ha : ∃ n : ℕ, a = n/(w:ℚ)
  · obtain ⟨n, rfl⟩ := ha
    rw [series_coeff hw (C c) n]
    simp [coeff_C, HahnSeries.C_apply, HahnSeries.coeff_single, hw.ne']
  · rw [series_coeff_zero hw (C c) a (fun n e ↦ ha ⟨n,e.symm⟩)]
    have nz : a ≠ 0 := fun h ↦ ha ⟨0, by simpa using h⟩
    simp [HahnSeries.C_apply, nz]

@[simp] theorem constantGenerator_val (c : algebraicClosure ℚ ℂ) :
    (constantGenerator c).value.val = HahnSeries.C (c:ℂ) :=
  (embed_series _ _).trans (seriesAt_constant _ _)

theorem constant_mem_tower_iff (c : ℂ) : HahnSeries.C c ∈ tower ↔ IsAlgebraic ℚ c := by
  constructor
  · intro h
    simpa [HahnSeries.C_apply] using tower_algebraic_coefficients ⟨_,h⟩ 0
  · intro h
    let v : algebraicClosure ℚ ℂ := ⟨c, mem_algebraicClosure_iff.mpr h⟩
    exact (constantGenerator_val v) ▸ (constantGenerator v).value.property

theorem constant_mem_levelOne (c : algebraicClosure ℚ ℂ) : (constantGenerator c).value ∈ slashFixed ⊤ := by
  intro g _
  rw [modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  ext z
  simp [constantGenerator, SL_slash_apply]

end OggCES.J0.CongruenceFourier
