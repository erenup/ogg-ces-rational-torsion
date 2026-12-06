import OggCES.CubicDepletedDescent

/-! # The translation character and cusp orders of t₉ -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier TernaryUnits UpperHalfPlane Function Filter
open scoped MatrixGroups Topology

/-- The actual t₉ has the same translation character as u_b, in the left-action convention. -/
theorem character_etaNine {M : ℕ} (mp : 0 < M) (three : 3 ∣ M) :
    let np := Nat.mul_pos (by decide : 0 < 3) mp
    let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
    IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0 < 3) (rationalEtaNine np nine)).val
      (upperDifference three) := by
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let t := rationalEtaNine np nine
  let E := (towerDivide tp).comp (fieldEmbedding (3*M))
  let P := degeneracy tp.ne' (dvd_refl (3*M))
  let u := rationalEtaCube np (dvd_mul_right 3 M)
  let v := rationalEtaCube mp three
  obtain ⟨w, eqv, _⟩ := rationalEtaCube_modular_unit mp three
  have nv : v ≠ 0 := fun e ↦ w.toMul.ne_zero (eqv.trans e)
  have a : IsTranslationCharacter M (E u) (upperDifference three) := character_eta mp three
  have b : IsTranslationCharacter M (E (P v)) 1 := character_rational_dilation v nv
  have c : IsTranslationCharacter M (E (t.toMul.val^3)) 1 := character_rational_cube three t
  have rel : t.toMul.val = u * P v / t.toMul.val^3 := by
    apply (eq_div_iff (pow_ne_zero 3 t.toMul.ne_zero)).mpr
    calc t.toMul.val*t.toMul.val^3 = t.toMul.val^4 := by ring
         _ = u*P v := rationalEtaNine_fourth mp three
  change IsTranslationCharacter M (E t.toMul.val) (upperDifference three)
  rw [rel, map_div₀, map_mul]
  simpa only [mul_one, div_one] using character_quotient (character_product a b) c

/-- At level nine the orders of t₉ itself are 1 at denominator 1, −1 at
denominator 9, and zero at the two cusps with denominator 3. -/
theorem etaNine_cusp_orders (g : SL(2, ℤ)) :
    let F := cuspGerm 9 etaNine g
    let d := (cuspLevelDivisor 9 (by decide) g).val
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 =
      ((if d = 1 then (1 : ℤ) else if d = 9 then -1 else 0) : WithTop ℤ) := by
  let F := cuspGerm 9 etaNine g
  let G := cuspGerm 9 (etaNine^8) g
  let d := (cuspLevelDivisor 9 (by decide) g).val
  obtain ⟨mG, ord⟩ := etaNine_eighth_cusp g
  have mer : MeromorphicAt F 0 := cusp_of_power (by decide : 0 < 9) (by decide : 0 < 8)
    etaNine_holomorphic etaNine_invariant g mG
  have germ : F^8 =ᶠ[𝓝[≠] (0:ℂ)] G := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [F, G, cuspGerm, cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq)]
  have mul : (8 : WithTop ℤ) * meromorphicOrderAt F 0 =
      ((if d = 1 then (8 : ℤ) else if d = 9 then -8 else 0) : WithTop ℤ) :=
    (meromorphicOrderAt_pow mer (n := 8)).symm.trans ((meromorphicOrderAt_congr germ).trans ord)
  let a : ℤ := if d = 1 then 1 else if d = 9 then -1 else 0
  have scale : (if d = 1 then (8 : ℤ) else if d = 9 then -8 else 0) = 8*a := by
    dsimp only [a]; split_ifs <;> decide
  have scaled : (8 : WithTop ℤ) * meromorphicOrderAt F 0 = ((8*a : ℤ) : WithTop ℤ) := by
    rw [← scale]
    split_ifs at mul ⊢ <;> exact mul
  refine ⟨mer, ?_⟩
  change meromorphicOrderAt F 0 = (if d = 1 then (1 : WithTop ℤ) else if d = 9 then -1 else 0)
  have cast_a : (a : WithTop ℤ) = (if d = 1 then (1 : WithTop ℤ) else if d = 9 then -1 else 0) := by
    dsimp only [a]; split_ifs <;> rfl
  rw [← cast_a]
  cases e : meromorphicOrderAt F 0 with
  | top =>
    rw [e, show (8 : WithTop ℤ)*⊤ = ⊤ by norm_num] at scaled
    exact (WithTop.top_ne_coe scaled).elim
  | coe k =>
    rw [e] at scaled
    change ((8*k : ℤ) : WithTop ℤ) = ((8*a : ℤ) : WithTop ℤ) at scaled
    have eqn : 8*k = 8*a := WithTop.coe_injective scaled
    exact congrArg (fun x : ℤ ↦ (x : WithTop ℤ)) (show k = a by omega)

end OggCES.J0.CubicDescent

