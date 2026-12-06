import OggCES.CubicEtaNineCharacter
import OggCES.CubicDeepEtaOrder

/-! # Correcting the translation character and cusp order before cyclic descent -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier CongruenceFourier FourierDivisor CubicCharacter PadicDisc LargePrime

/-- The width-one cusp order is a homomorphism on nonzero rational modular functions. -/
def cuspOrderHom (N : ℕ) : Functions N →+ ℤ where
  toFun := cuspOrder
  map_zero' := by
    change ((JFourier.asLaurent ℂ) 1).order = 0
    rw [map_one, HahnSeries.order_one]
  map_add' f g := by
    have nz (k : Functions N) : (JFourier.asLaurent ℂ) k.toMul.val.val ≠ 0 :=
      (map_ne_zero _).mpr (fun e ↦ k.toMul.ne_zero (Subtype.ext e))
    change ((JFourier.asLaurent ℂ) (f.toMul.val.val*g.toMul.val.val)).order = _ 
    rw [map_mul, HahnSeries.order_mul (nz f) (nz g)]
    rfl

/-- Multiplication by powers of t₉ and a unit with trivial c_T and nonzero order
modulo three corrects both obstructions. The resulting factorization is in the
rational function field, and its lower factor has triple interior orders. -/
theorem corrected_cyclic_descent {M : ℕ} (mp : 0 < M) (three : 3 ∣ M) (f w : Functions (3*M))
    (inside : InteriorMultiple 3 f) (unit : openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne' w = 0)
    (order : (cuspOrder w : ZMod 3) ≠ 0)
    (trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0 < 3) w).val 1)
    (character : ∃ i : ZMod 3, IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0 < 3) f).val
      (upperDifference three^i.val)) :
    let δ := (Units.map (degeneracy (by decide : 3 ≠ 0) (dvd_refl (3*M))).toMonoidHom).toAdditive
    ∃ (u : Functions (3*M)) (v : Functions M) (h : Functions (3*M)),
      openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne' u = 0 ∧ InteriorMultiple 3 v ∧ f = u+δ v+3 • h := by
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  let δ := (Units.map (degeneracy tp.ne' (dvd_refl (3*M))).toMonoidHom).toAdditive
  let E := (towerDivide tp).comp (fieldEmbedding (3*M))
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let t := rationalEtaNine np nine
  have dt : openDivisor np.ne' t = 0 := (rationalEtaNine_spec np nine).2.1
  have ct : IsTranslationCharacter M (E t.toMul.val) (upperDifference three) := character_etaNine mp three
  obtain ⟨i,ci⟩ := character
  change IsTranslationCharacter M (E f.toMul.val) _ at ci
  change IsTranslationCharacter M (E w.toMul.val) _ at trivial
  let f₁ := f-i.val • t
  have quotient (s a : Functions (3*M)) (j : ℕ) : (s-j • a).toMul.val = s.toMul.val/a.toMul.val^j := by
    simp [toMul_sub, toMul_nsmul]
  have c₁ : IsTranslationCharacter M (E f₁.toMul.val) 1 := by
    rw [show f₁ = f-i.val • t from rfl, quotient, map_div₀, map_pow]
    simpa only [div_self'] using character_quotient ci (character_natpow ct i.val)
  let j : ZMod 3 := (cuspOrder f₁ : ZMod 3)/(cuspOrder w : ZMod 3)
  let f₂ := f₁-j.val • w
  have c₂ : IsTranslationCharacter M (ParabolicNorm.dividedUnit tp f₂).val 1 := by
    change IsTranslationCharacter M (E f₂.toMul.val) 1
    rw [show f₂ = f₁-j.val • w from rfl, quotient, map_div₀, map_pow]
    simpa only [one_pow, div_one] using character_quotient c₁ (character_natpow trivial j.val)
  have ord₂ : (3 : ℤ) ∣ cuspOrder f₂ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (((cuspOrderHom (3*M)) (f₁-j.val • w) : ℤ) : ZMod 3) = 0
    rw [map_sub, map_nsmul, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    change (cuspOrder f₁ : ZMod 3) - ((cuspOrder f₁ : ZMod 3)/(cuspOrder w : ZMod 3))*(cuspOrder w : ZMod 3) = 0
    rw [div_mul_cancel₀ _ order, sub_self]
  have iu (a : Functions (3*M)) (da : openDivisor np.ne' a = 0) : InteriorMultiple 3 a :=
    interior_of_open np a ⟨0, by rw [da, nsmul_zero]⟩
  have i₂ : InteriorMultiple 3 f₂ := interior_sub_nsmul (interior_sub_nsmul inside (iu t dt) i.val) (iu w unit) j.val
  obtain ⟨v,h,iv,fac,_⟩ := cyclic_descent mp three f₂ i₂ ord₂ c₂
  have ed : f₂ = δ v + 3 • h := Additive.toMul.injective (Units.ext fac)
  refine ⟨i.val • t + j.val • w, v, h, ?_, iv, ?_⟩
  · rw [map_add, map_nsmul, map_nsmul, dt, unit, nsmul_zero, nsmul_zero, add_zero]
  · calc f = (i.val • t + j.val • w) + f₂ := by dsimp only [f₂,f₁]; abel
         _ = _ := by rw [ed]; abel

end OggCES.J0.CubicDescent

