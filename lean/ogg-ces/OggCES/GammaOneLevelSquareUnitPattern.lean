import OggCES.GammaOneLevelSquareYangUnit
import OggCES.GammaOneDilationFourierPattern

/-! # Fourier data after correcting a single residual exponent at level p² -/

noncomputable section
namespace OggCES.J1.Yang
open AlgebraicCurve ModularCurve OggCES.J0 OggCES.J1.Cuspidal OggCES.J1.Dilation OggCES.J1.HeckeRelation
variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "L" => p*p

omit [Fact p.Prime] in
private theorem rep_scale (k : ℕ) : representative (p*p) (p*k) = p*representative p k := by
  unfold representative
  rw [Nat.mul_mod_mul_left,← Nat.mul_sub,← mul_min_of_nonneg _ _ (Nat.zero_le p)]

/-- Below level p² the Fourier pattern of E_p^12 is supported on the
classes ±p, with value twelve on these classes. -/
theorem levelSquareUnit_pattern_away (large : 5 ≤ p) (n : ℕ) (pos : 0<n) (away : ¬L∣n) :
    Fourier.pattern L p (.ofMul (levelSquareUnit large)) n =
      patternB p (fun k => if representative p k=1 then (12 : ZMod p) else 0) n := by
  let hp := (Fact.out : p.Prime).pos
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  unfold levelSquareUnit
  rw [rationalFunction_pattern_at _ _ _ _ _ pos,if_neg away]
  change ((if representative L n=p then 12 else 0 : ℤ) : ZMod p) = _
  by_cases d : p ∣ n
  · obtain ⟨k,rfl⟩ := d
    have eqn : p*representative p k=p ↔ representative p k=1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hp (h.trans (Nat.mul_one p).symm)
      · intro h
        rw [h,Nat.mul_one]
    rw [rep_scale,patternB,if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left _ hp]
    by_cases e : representative p k=1 <;> simp [eqn,e]
  · have ne : representative L n ≠ p := by
      intro e
      obtain ⟨_,cls⟩ := representative_spec (odd.mul odd) away
      rw [e] at cls
      let ρ := ZMod.castHom (dvd_mul_right p p) (ZMod p)
      apply d
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rcases cls with c|c
      · simpa only [map_natCast,ZMod.natCast_self] using congrArg ρ c
      · simpa only [map_neg,map_natCast,ZMod.natCast_self,neg_zero] using congrArg ρ c
    simp [patternB,d,ne]

/-- Removing the p²-level Yang unit from the dilated twelfth power leaves
a function whose exponents are supported on p²ℕ. -/
theorem corrected_dilation_support (large : 5 ≤ p) (g : Fˣ) (a : ℕ)
    (res : ∀ n>0, ¬p∣n → Fourier.pattern p p (.ofMul g) n =
      if representative p n=1 then (a : ZMod p) else 0) :
    let G := Units.map (dilationPull (Fact.out : p.Prime).pos).toMonoidHom g
    ∀ n > 0, ¬L∣n → Fourier.pattern L p (.ofMul (G^12/levelSquareUnit large^a)) n = 0 := by
  intro G n pos away
  rw [ofMul_div,ofMul_pow,ofMul_pow,map_sub,map_nsmul,map_nsmul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
  change 12 • Fourier.pattern L p (.ofMul (Units.map (dilationPull _).toMonoidHom g)) n -
    a • Fourier.pattern L p (.ofMul (levelSquareUnit large)) n = 0
  rw [dilationPull_pattern,levelSquareUnit_pattern_away large n pos away]
  by_cases d : p∣n
  · obtain ⟨k,rfl⟩ := d
    have off : ¬p∣k := fun h => away (Nat.mul_dvd_mul_left _ h)
    have kp : 0<k := Nat.pos_of_mul_pos_left pos
    simp only [patternB,if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,res k kp off]
    split_ifs <;> simp [nsmul_eq_mul,mul_comm]
  · simp [patternB,d]

end OggCES.J1.Yang

