module

public import OggCES.CongruenceTowerTranslation

/-! Compatible parabolic translations at all widths. On every finite-width
series a character of ℚ/ℤ agrees with a genuine integral translation. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open PowerSeries

/-- Characters of rational exponents trivial on integer exponents. -/
def cuspCharacters : Subgroup Character where
  carrier := {χ | χ (Multiplicative.ofAdd (1:ℚ)) = 1}
  one_mem' := rfl
  mul_mem' {χ ψ} h k := by change χ _ * ψ _ = 1; rw [h,k,one_mul]
  inv_mem' {χ} h := by change (χ _)⁻¹ = 1; rw [h,inv_one]

private theorem at_fraction (χ : Character) (w n : ℕ) :
    χ (Multiplicative.ofAdd ((n:ℚ)/w)) = χ (Multiplicative.ofAdd (1/(w:ℚ)))^n := by
  rw [← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [div_eq_mul_inv,nsmul_eq_mul]

/-- On denominator w the phase is a power of the actual complex root
of unity exp(2πi/w). -/
theorem finite_translation (χ : cuspCharacters) {w : ℕ} (hw : 0 < w) :
    ∃ a : ℕ, a < w ∧ ∀ n : ℕ, χ.val (Multiplicative.ofAdd ((n:ℚ)/w)) =
      (translationCharacter^(a:ℤ)) (Multiplicative.ofAdd ((n:ℚ)/w)) := by
  let _ : NeZero w := ⟨hw.ne'⟩
  let u := χ.val (Multiplicative.ofAdd (1/(w:ℚ)))
  have root : (u:ℂ)^w = 1 := by
    have eqn := at_fraction χ.val w w
    rw [div_self (Nat.cast_ne_zero.mpr hw.ne'),χ.property] at eqn
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val eqn.symm
  obtain ⟨a,ha,ev⟩ := (RationalTranslation.phase_primitive hw).eq_pow_of_pow_eq_one root
  refine ⟨a,ha,fun n ↦ Units.ext ?_⟩
  rw [at_fraction,Units.val_pow_eq_pow_val,phase_character hw]
  change (u:ℂ)^n = ((unitAt hw (a:ℤ)):ℂ)^n
  simp only [unitAt,zpow_natCast,Units.val_pow_eq_pow_val,Units.val_mk0,ev]

theorem agree_at_width {w : ℕ} (hw : 0 < w) {χ ψ : Character}
    (agree : ∀ n : ℕ, χ (Multiplicative.ofAdd ((n:ℚ)/w)) = ψ (Multiplicative.ofAdd ((n:ℚ)/w)))
    (x : Laurent) : twistEquiv χ (embedAt hw x) = twistEquiv ψ (embedAt hw x) := by
  have series (S : PowerSeries ℂ) : twistEquiv χ (seriesAt hw S) = twistEquiv ψ (seriesAt hw S) := by
    ext q
    change (χ (Multiplicative.ofAdd q):ℂ)*(seriesAt hw S).coeff q = (ψ (Multiplicative.ofAdd q):ℂ)*_
    by_cases h : ∃ n : ℕ, (n:ℚ)/w = q
    · obtain ⟨n,rfl⟩ := h
      rw [agree]
    · rw [series_coeff_zero hw _ _ (by simpa using h),mul_zero,mul_zero]
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀,embed_series,series]

theorem atLevel_character (χ : cuspCharacters) {w : ℕ} (hw : 0 < w)
    {x : PuiseuxAmbient} (mem : x ∈ atLevel hw) : twistEquiv χ.val x ∈ atLevel hw := by
  obtain ⟨a,_,agree⟩ := finite_translation χ hw
  obtain ⟨y,hy,rfl⟩ := mem
  rw [agree_at_width hw agree]
  exact atLevel_translate hw a ⟨y,hy,rfl⟩

theorem tower_character (χ : cuspCharacters) {x : PuiseuxAmbient} (mem : x ∈ tower) :
    twistEquiv χ.val x ∈ tower := by
  obtain ⟨w,hw⟩ := mem_tower.mp mem
  exact mem_tower.mpr ⟨w,atLevel_character χ _ hw⟩

/-- The resulting automorphism of the directed union of congruence fields. -/
def towerAutomorphism (χ : cuspCharacters) : tower ≃+* tower where
  toFun x := ⟨_,tower_character χ x.property⟩
  invFun x := ⟨_,tower_character χ⁻¹ x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (twistEquiv χ.val).left_inv x.val
  right_inv x := by
    apply Subtype.ext
    exact (twistEquiv χ.val).right_inv x.val
  map_add' x y := Subtype.ext (map_add (twistEquiv χ.val) _ _)
  map_mul' x y := Subtype.ext (map_mul (twistEquiv χ.val) _ _)

/-- Conjugating the phases by a coefficient automorphism still gives
an actual automorphism of the congruence tower. -/
def galoisCharacter (σ : ℂ ≃+* ℂ) (χ : cuspCharacters) : cuspCharacters :=
  ⟨conjugateCharacter σ χ.val,by
    change Units.map σ.toMonoidHom (χ.val (Multiplicative.ofAdd (1:ℚ))) = 1
    rw [χ.property,map_one]⟩

theorem coefficient_conjugates_translation (σ : ℂ ≃+* ℂ) (χ : cuspCharacters) (x : tower) :
    coefficientEquiv σ ((towerAutomorphism χ x : tower):PuiseuxAmbient) =
      twistEquiv (galoisCharacter σ χ).val (coefficientEquiv σ x.val) :=
  conjugate_twist _ _ _

end OggCES.J0.CongruenceFourier
