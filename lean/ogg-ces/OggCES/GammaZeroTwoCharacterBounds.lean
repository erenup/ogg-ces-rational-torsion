import OggCES.GammaZeroTwoOcticExponent
import OggCES.CubicCongruenceElimination

/-! # Bounds on both character values at a 2-power congruence level -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

/-- A lift with first column (3,2^(f+1)) conjugates translation to its
ninth power after reducing modulo 2^f. -/
theorem translation_ninth_conjugate (f : ℕ) :
    ∃ D : Gamma0 2, reduceOn 2 (2^f) (D*translation 2) =
      reduceOn 2 (2^f) (translation 2^9*D) := by
  have cop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  obtain ⟨a, b, bez⟩ := (show IsCoprime (3 : ℤ) (2^(f+1)) from cop.pow_right)
  let c : ℤ := 2^(f+1)
  let D : Gamma0 2 := ⟨⟨!![3,-b;c,a], by
    rw [det_fin_two]
    change 3*a - -b*c = 1
    dsimp [c]
    linear_combination bez⟩, by
      change ((c : ℤ) : ZMod 2) = 0
      simp [c, pow_succ, show (2:ZMod 2) = 0 by decide]⟩
  have zero : (c : ZMod (2^f)) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨2, ?_⟩
    simp [c, pow_succ]
  have inv : (3 : ZMod (2^f))*(a : ZMod (2^f)) = 1 := by
    have e := congrArg (Int.cast (R := ZMod (2^f))) (show a*3+b*c=1 from bez)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, zero, mul_zero, add_zero] at e
    rwa [mul_comm] 
  refine ⟨D, ?_⟩
  have T9 : (translation 2^9).val.val = !![1,9;0,1] := by decide
  ext i j
  change (((D.val.val * (translation 2).val.val) i j : ℤ) : ZMod (2^f)) =
    ((((translation 2^9).val.val * D.val.val) i j : ℤ) : ZMod (2^f))
  rw [T9]
  change (((!![3,-b;c,a] * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)) i j : ℤ) : ZMod (2^f)) =
    ((((!![1,9;0,1] : Matrix (Fin 2) (Fin 2) ℤ) * (!![3,-b;c,a] : Matrix (Fin 2) (Fin 2) ℤ)) i j : ℤ) : ZMod (2^f))
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, zero]
  linear_combination -3*inv

theorem levelTwo_translation_eighth {A : Type*} [CommGroup A] {f : ℕ} (χ : Gamma0 2 →* A)
    (per : CongruenceAt (2^f) χ) : (χ (translation 2))^8 = 1 := by
  obtain ⟨D, eqn⟩ := translation_ninth_conjugate f
  have v := per.eq_of_reduce_eq eqn
  rw [map_mul, map_mul, map_pow, mul_comm (χ D)] at v
  have nine := mul_right_cancel v
  apply mul_right_cancel (b := χ (translation 2))
  rw [one_mul, ← pow_succ]
  exact nine.symm

theorem levelTwo_elliptic_fourth {A : Type*} [Group A] (χ : Gamma0 2 →* A) : (χ ellipticTwo)^4 = 1 := by
  rw [← map_pow, show ellipticTwo^4 = 1 by decide, map_one]

theorem levelTwo_character_ext {A : Type*} [Group A] {χ ψ : Gamma0 2 →* A}
    (ht : χ (translation 2) = ψ (translation 2)) (hr : χ ellipticTwo = ψ ellipticTwo) : χ = ψ := by
  have total : (⊤ : Subgroup (Gamma0 2)) ≤ χ.eqLocus ψ := by
    rw [← gammaZeroTwo_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ht
    · exact hr
  exact DFunLike.ext _ _ fun g ↦ total (Subgroup.mem_top g)

theorem octic_principal {g : Gamma0 2} (h : g.val ∈ Gamma 16) : octicExponent g = 0 := by
  have mat : reduceOn 2 16 g = reduceOn 2 16 1 := (Gamma_mem'.mp h).trans (map_one _).symm
  exact (octic_residue (g := g) (h := 1) fun i j ↦ congrArg (fun x : SL(2,ZMod 16) ↦ x i j) mat).trans octic_one

end OggCES.J0.DyadicCharacter

