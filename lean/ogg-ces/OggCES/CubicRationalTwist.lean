import OggCES.CubicTwistFieldNorm
import OggCES.CubicTwistCharacter

/-! # The product of fractional translates as a rational modular function of the original level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier ParabolicNorm PadicDisc LargePrime
open FourierDivisor TernaryUnits

/-- The norm to level M pulled back to level rM along z ↦ rz. -/
def normTwist {M r : ℕ} (hm : 0 < M) (hr : r.Prime) : Functions (r*M) →+ Functions (r*M) :=
  (Units.map (degeneracy hr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive.comp (fieldNorm hm hr)

theorem normTwist_product {M r : ℕ} [Fact r.Prime] (hm : 0 < M) (bad : r ∣ M) (f : Functions (r*M)) :
    let hr := (Fact.out (p := r.Prime)).pos
    fieldEmbedding (r*M) (normTwist hm Fact.out f).toMul.val = twistProduct hr 1 (fieldEmbedding (r*M) f.toMul.val) := by
  let prime : r.Prime := Fact.out
  change fieldEmbedding (r*M) (degeneracy prime.ne_zero (dvd_refl (r*M)) (fieldNorm hm prime f).toMul.val) = _
  rw [show fieldEmbedding (r*M) (degeneracy prime.ne_zero (dvd_refl (r*M)) (fieldNorm hm prime f).toMul.val) =
      towerMultiply prime.pos (fieldEmbedding M (fieldNorm hm prime f).toMul.val) from
    (multiply_degeneracy prime.pos _ _).symm, parabolic_norm_product hm bad, map_prod]
  unfold twistProduct
  apply Finset.prod_congr rfl
  intro j _
  simp only [one_mul]
  rfl

theorem normTwist_allowed {M r p : ℕ} [Fact r.Prime] (hm : 0 < M) (f : Functions (r*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos (Fact.out (p := r.Prime)).pos hm).ne') p f) :
    Allowed (openDivisor (Nat.mul_pos (Fact.out (p := r.Prime)).pos hm).ne') p (normTwist hm Fact.out f) := by
  let prime : r.Prime := Fact.out
  let high := Nat.mul_pos prime.pos hm
  obtain ⟨D, hd⟩ := allowed
  refine ⟨Degeneracy.pullDivisor hm.ne' high.ne' prime.ne_zero (dvd_refl (r*M)) (BadHecke.pushDivisor (r := r) hm D), ?_⟩
  change openDivisor high.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
      (fieldNorm hm prime f)) = _
  rw [Degeneracy.pull_principal, fieldNorm_divisor, hd, map_nsmul, map_nsmul]

theorem normTwist_pattern {M r : ℕ} [Fact r.Prime] (p : ℕ) [Fact p.Prime] (hm : 0 < M)
    (bad : r ∣ M) (f : Functions (r*M)) :
    rationalFourierPattern p (r*M) (normTwist hm Fact.out f) =
      patternB r (patternU r (rationalFourierPattern p (r*M) f)) := by
  rw [← fieldNorm_pattern hm p bad f]
  funext n
  exact pattern_of_dilation p (Fact.out (p := r.Prime)).ne_zero (dvd_refl (r*M)) _ _ rfl n

/-- The paper's function g^(r) exists in the same rational modular function field
when r² divides the level. Its open divisor and its normalized Euler pattern are explicit. -/
theorem rational_twist {N r : ℕ} [Fact r.Prime] (p : ℕ) [Fact p.Prime] (hn : 0 < N)
    (level : r^2 ∣ N) (f : Functions N) (allowed : Allowed (openDivisor hn.ne') p f) :
    ∃ w : Functions N, fieldEmbedding N w.toMul.val =
        twistProduct (Fact.out (p := r.Prime)).pos 1 (fieldEmbedding N f.toMul.val) ∧
      Allowed (openDivisor hn.ne') p w ∧
      rationalFourierPattern p N w = patternB r (patternU r (rationalFourierPattern p N f)) := by
  have prime : r.Prime := Fact.out
  obtain ⟨M, rfl⟩ := (dvd_pow_self r (by decide : 2 ≠ 0)).trans level
  have hm : 0 < M := Nat.pos_of_mul_pos_left hn
  have bad : r ∣ M := Nat.dvd_of_mul_dvd_mul_left prime.pos (by simpa only [pow_two] using level)
  exact ⟨normTwist hm prime f, normTwist_product hm bad f, normTwist_allowed hm f allowed,
    normTwist_pattern p hm bad f⟩

end OggCES.J0.CubicDescent

