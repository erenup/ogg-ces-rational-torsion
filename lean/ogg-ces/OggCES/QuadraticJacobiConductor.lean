import OggCES.JacobiResidueCharacter
import OggCES.QuadraticDirichletCRT
import OggCES.QuadraticDirichletRestriction

/-! # Expressing the quadratic characters of an odd level by Jacobi symbols -/

noncomputable section
namespace OggCES.J0.DyadicCharacter

private theorem jacobi_inflate_one (K : Type*) [Field K] (N : ℕ) :
    (jacobiUnits 1 K).comp (ZMod.unitsMap (one_dvd N)) = 1 := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  change (jacobiSym _ 1 : K) = 1
  rw [jacobiSym.one_right, Int.cast_one]

private theorem jacobi_prime_nontrivial {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2)
    (K : Type*) [Field K] [CharZero K] : jacobiUnits p K ≠ 1 := by
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let n : ℤ := u.val.val
  have en : (n : ZMod p) = u.val := by simp only [n, Int.cast_natCast, ZMod.natCast_zmod_val]
  have js : jacobiSym n p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, en, hu]
  intro tr
  have val := congrArg Units.val (DFunLike.congr_fun tr u)
  rw [jacobiUnits_intCast n u en, js] at val
  have bad : (-1 : K) = 1 := by simpa only [Int.cast_neg, Int.cast_one, MonoidHom.one_apply, Units.val_one] using val
  exact (by norm_num : (-1 : K) ≠ 1) bad

/-- Every quadratic character of the units at an odd level is induced
by the Jacobi symbol of a positive divisor of the level. -/
theorem quadratic_character_jacobi_divisor {N : ℕ} (np : 0 < N) (odd : Odd N)
    {K : Type*} [Field K] [CharZero K] (χ : (ZMod N)ˣ →* Kˣ) (sq : ∀ u, χ u ^ 2 = 1) :
    ∃ (d : ℕ+) (hd : (d : ℕ) ∣ N), χ = (jacobiUnits d K).comp (ZMod.unitsMap hd) := by
  revert np odd χ
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro _ _ χ _
    refine ⟨⟨1, one_pos⟩, dvd_refl 1, ?_⟩
    apply MonoidHom.ext
    intro u
    rw [show u = 1 from Subsingleton.elim _ _, map_one, map_one]
  | prime_pow p n prime pos =>
    intro np odd χ sq
    let : Fact p.Prime := ⟨prime⟩
    let : NeZero (p ^ n) := ⟨np.ne'⟩
    let d := dvd_pow_self p pos.ne'
    have po := odd.of_dvd_nat d
    have p2 : p ≠ 2 := by obtain ⟨k, hk⟩ := po; omega
    let := ZMod.isCyclic_units_of_prime_pow p prime p2 n
    let ψ := (jacobiUnits p K).comp (ZMod.unitsMap d)
    have nontrivial : ψ ≠ 1 := by
      intro tr
      apply jacobi_prime_nontrivial p2 K
      apply MonoidHom.ext
      intro u
      obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective d u
      exact DFunLike.congr_fun tr v
    rcases quadratic_eq_one_or_generator χ ψ nontrivial sq (fun u ↦ jacobiUnits_sq K _) with tr | eqn
    · exact ⟨1, one_dvd _, tr.trans (jacobi_inflate_one K _).symm⟩
    · exact ⟨⟨p, prime.pos⟩, d, eqn⟩
  | coprime a b ha hb cop ia ib =>
    intro _ odd χ sq
    let da := dvd_mul_right a b
    let db := dvd_mul_left b a
    obtain ⟨χa, χb, sa, sb, factor⟩ := quadratic_character_coprime cop χ sq
    obtain ⟨m, ma, em⟩ := ia (by omega) (odd.of_dvd_nat da) χa sa
    obtain ⟨n, nb, en⟩ := ib (by omega) (odd.of_dvd_nat db) χb sb
    have dvd := Nat.mul_dvd_mul ma nb
    let : NeZero ((m : ℕ) * n) := ⟨(Nat.mul_pos m.property n.property).ne'⟩
    refine ⟨m * n, dvd, ?_⟩
    change χ = (jacobiUnits ((m : ℕ) * n) K).comp (ZMod.unitsMap dvd)
    rw [factor, em, en, jacobiUnits_mul]
    simp only [MonoidHom.mul_comp, MonoidHom.comp_assoc, ZMod.unitsMap_comp]

/-- For an even quadratic character the inducing divisor can be chosen
congruent to one modulo four. -/
theorem even_quadratic_jacobi_divisor {N : ℕ} (np : 0 < N) (odd : Odd N)
    {K : Type*} [Field K] [CharZero K] (χ : (ZMod N)ˣ →* Kˣ) (central : χ (-1) = 1)
    (sq : ∀ u, χ u ^ 2 = 1) :
    ∃ (d : ℕ+) (hd : (d : ℕ) ∣ N), (d : ℕ) % 4 = 1 ∧ χ = (jacobiUnits d K).comp (ZMod.unitsMap hd) := by
  obtain ⟨d, hd, eqn⟩ := quadratic_character_jacobi_divisor np odd χ sq
  refine ⟨d, hd, ?_, eqn⟩
  have od := odd.of_dvd_nat hd
  by_contra no
  have rem : (d : ℕ) % 4 = 3 := by obtain ⟨k, hk⟩ := od; omega
  have proj : ((-1 : ℤ) : ZMod d) = (ZMod.unitsMap hd (-1) : ZMod d) := by
    change ((-1 : ℤ) : ZMod d) = ZMod.castHom hd (ZMod d) (-1)
    rw [map_neg, map_one, Int.cast_neg, Int.cast_one]
  have ev := congrArg Units.val central
  rw [eqn, MonoidHom.comp_apply, jacobiUnits_intCast (-1) _ proj, jacobiSym.at_neg_one od,
    ZMod.χ₄_nat_three_mod_four rem] at ev
  have bad : (-1 : K) = 1 := by simpa only [Int.cast_neg, Int.cast_one, Units.val_one] using ev
  exact (by norm_num : (-1 : K) ≠ 1) bad

end OggCES.J0.DyadicCharacter

