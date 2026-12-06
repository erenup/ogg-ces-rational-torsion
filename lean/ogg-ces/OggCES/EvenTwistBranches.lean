import OggCES.CubicTwistCharacter
import OggCES.EvenFourRatEig

/-! # The twist-norm at the prime two (paper, Lemma idx2, Step 2)

For an odd prime `r` with `r² ∣ M` and `γ ∈ Γ₀(M) ∩ Γ⁰(2)`, the translations by `2j/r`
are permuted by `γ`: `τ_{2j} γ = h_j τ_{2π(j)}` with integral `h_j` in the same group. For a
two-primary congruence character `χ` of `Γ₀(M) ∩ Γ⁰(2)`, `∏ χ(h_j) = χ(γ)^r`, because `h_j`
agrees with `T^{2jt} γ T^{-2π(j)t}` away from `r` (`rt ≡ 1`) and is upper unipotent modulo
`r` relative to it. Hence the product of the `r` translates of an eigenfunction with
character `χ` is an eigenfunction with character `χʳ`. This is the port of the cubic
argument to `ℓ = 2`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier CubicDescent DyadicCohomology
open scoped MatrixGroups

/-! ### Eigenfunctions with two-primary multipliers -/

/-- `y` is an eigenfunction of `H` for the right slash action, with multiplier `χ`. -/
def SlashEigen (H : Subgroup SL(2,ℤ)) (y : tower) (χ : H →* Mu) : Prop :=
  ∀ g : H, modularSlash g.val y = (towerMu (χ g)).val * y

theorem towerMu_injective : Function.Injective towerMu := by
  intro a b h
  apply Subtype.ext
  apply Units.ext
  have := congrArg (fun u : towerˣ ↦ u.val.val) h
  simp only [towerMu_expansion] at this
  exact HahnSeries.C_injective this

theorem slash_towerMu (g : SL(2,ℤ)) (b : Mu) : modularSlash g (towerMu b).val = (towerMu b).val :=
  (principalMu 1 b).val.property g (mem_Gamma_one g)

theorem towerMu_val_ne (b : Mu) : (towerMu b).val ≠ 0 := (towerMu b).ne_zero

/-- Scalars with a two-power root of unity ratio define a multiplier. -/
theorem slashEigen_exists {H : Subgroup SL(2,ℤ)} {y : tower} (ny : y ≠ 0)
    (scalar : ∀ g : H, ∃ b : Mu, modularSlash g.val y = (towerMu b).val * y) :
    ∃ χ : H →* Mu, SlashEigen H y χ := by
  choose rot law using scalar
  refine ⟨{ toFun := rot, map_one' := ?_, map_mul' := ?_ }, law⟩
  · apply towerMu_injective
    apply Units.ext
    apply mul_right_cancel₀ ny
    rw [← law, Subgroup.coe_one, modularSlash_one, map_one, Units.val_one, one_mul]
  · intro g h
    apply towerMu_injective
    apply Units.ext
    apply mul_right_cancel₀ ny
    rw [← law, Subgroup.coe_mul, modularSlash_mul, law g, map_mul, slash_towerMu, law h, map_mul,
      Units.val_mul]
    ring

theorem slashEigen_mul {H : Subgroup SL(2,ℤ)} {x y : tower} {χ ψ : H →* Mu}
    (hx : SlashEigen H x χ) (hy : SlashEigen H y ψ) : SlashEigen H (x*y) (χ*ψ) := by
  intro g
  rw [map_mul, hx g, hy g, MonoidHom.mul_apply, map_mul, Units.val_mul]
  ring

theorem slashEigen_inv {H : Subgroup SL(2,ℤ)} {x : tower} {χ : H →* Mu}
    (hx : SlashEigen H x χ) : SlashEigen H x⁻¹ χ⁻¹ := by
  intro g
  rw [map_inv₀, hx g, MonoidHom.inv_apply, map_inv, Units.val_inv_eq_inv_val, mul_inv]

theorem slashEigen_div {H : Subgroup SL(2,ℤ)} {x y : tower} {χ ψ : H →* Mu}
    (hx : SlashEigen H x χ) (hy : SlashEigen H y ψ) : SlashEigen H (x/y) (χ/ψ) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact slashEigen_mul hx (slashEigen_inv hy)

theorem slashEigen_pow {H : Subgroup SL(2,ℤ)} {x : tower} {χ : H →* Mu}
    (hx : SlashEigen H x χ) (n : ℕ) : SlashEigen H (x^n) (χ^n) := by
  intro g
  rw [map_pow, hx g, MonoidHom.pow_apply, map_pow, Units.val_pow_eq_pow_val, mul_pow]

/-- A two-primary multiplier has a period. -/
theorem slashEigen_period {H : Subgroup SL(2,ℤ)} {y : tower} (ny : y ≠ 0) {χ : H →* Mu}
    (law : SlashEigen H y χ) : ∃ m : ℕ+, ∀ g : H, g.val ∈ Gamma m → χ g = 1 := by
  obtain ⟨m, mem⟩ := exists_principal_fixed y
  refine ⟨m, fun g hg ↦ towerMu_injective (Units.ext (mul_right_cancel₀ ny ?_))⟩
  rw [← law g, map_one, Units.val_one, one_mul]
  exact mem g.val hg

/-! ### Branches -/

/-- The cleared translation `r τ_{2j}`. -/
def clearedTranslationTwo (r : ℕ) (j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(r : ℤ), 2 * j; 0, r]

/-- `τ_{2j} g = h τ_{2k}`, with the same diagonal residues modulo `r`. -/
structure IsTwistBranchTwo (r : ℕ) (j k : ℤ) (g h : SL(2, ℤ)) : Prop where
  commutes : clearedTranslationTwo r j * g.val = h.val * clearedTranslationTwo r k
  lowerLeft : h 1 0 = g 1 0
  upperLeft : (h 0 0 : ZMod r) = (g 0 0 : ZMod r)
  lowerRight : (h 1 1 : ZMod r) = (g 1 1 : ZMod r)

private theorem exists_twist_branch_two {M r : ℕ} (g : descentSubgroup M 2)
    (u v C t : ℤ) (hc : g.val 1 0 = (r : ℤ)^2 * C)
    (ht : u * g.val 1 1 - v * g.val 0 0 = (r : ℤ) * t) :
    ∃ h : descentSubgroup M 2, IsTwistBranchTwo r u v g.val h.val := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  change u * d - v * a = _ at ht
  change c = _ at hc
  have det : a * d - b * c = 1 := (det_fin_two g.val.val).symm.trans g.val.property
  let h : SL(2, ℤ) := ⟨!![a + 2*u*r*C, b + 2*t - 4*u*v*C; c, d - 2*v*r*C], by
    rw [det_fin_two_of, hc]
    rw [hc] at det
    linear_combination det + 2 * (r : ℤ) * C * ht⟩
  have mem : h ∈ descentSubgroup M 2 := by
    constructor
    · exact g.property.1
    · change (((b + 2*t - 4*u*v*C : ℤ)) : ZMod 2) = 0
      have hb : (b : ZMod 2) = 0 := g.property.2
      push_cast
      simp [hb, show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]
  refine ⟨⟨h, mem⟩, ?_, rfl, ?_, ?_⟩
  · have mat : g.val.val = !![a, b; c, d] := g.val.val.eta_fin_two
    rw [mat]
    change !![(r : ℤ), 2*u; 0, r] * !![a, b; c, d] =
      !![a + 2*u*r*C, b + 2*t - 4*u*v*C; c, d - 2*v*r*C] * !![(r : ℤ), 2*v; 0, r]
    simp only [Matrix.mul_fin_two, zero_mul, mul_zero, add_zero, zero_add, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
    linear_combination 2 * ht
  · change ((a + 2*u*r*C : ℤ) : ZMod r) = (a : ZMod r)
    simp
  · change ((d - 2*v*r*C : ℤ) : ZMod r) = (d : ZMod r)
    simp

/-- At `r² ∣ M` the translations by `2j/r` are permuted by every `γ ∈ Γ₀(M) ∩ Γ⁰(2)`. -/
theorem twist_branches_two {M r : ℕ} (prime : r.Prime) (level : r^2 ∣ M)
    (g : descentSubgroup M 2) :
    ∃ π : Equiv.Perm (ZMod r), ∃ h : ZMod r → descentSubgroup M 2,
      ∀ j, IsTwistBranchTwo r j.val (π j).val g.val (h j).val := by
  let _ : Fact r.Prime := ⟨prime⟩
  have dc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1)
  obtain ⟨C, hc⟩ := (show (r : ℤ)^2 ∣ (M : ℤ) by exact_mod_cast level).trans dc
  have cz : (g.val 1 0 : ZMod r) = 0 := by rw [hc]; simp
  have det := congrArg (Int.cast (R := ZMod r)) ((det_fin_two g.val.val).symm.trans g.val.property)
  have ad : (g.val 0 0 : ZMod r) * (g.val 1 1 : ZMod r) = 1 := by simpa [cz] using det
  let d : ZMod r := g.val 1 1
  have nd : d ≠ 0 := by intro z; change (g.val 0 0 : ZMod r) * d = 1 at ad; simp [z] at ad
  let π := Equiv.mulRight₀ (d^2) (pow_ne_zero 2 nd)
  have rep (j : ZMod r) : ∃ h : descentSubgroup M 2,
      IsTwistBranchTwo r j.val (π j).val g.val h.val := by
    have div : (r : ℤ) ∣ (j.val : ℤ) * g.val 1 1 - ((π j).val : ℤ) * g.val 0 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      change j * d - (j * d^2) * (g.val 0 0 : ZMod r) = 0
      change (g.val 0 0 : ZMod r) * d = 1 at ad
      linear_combination -j * d * ad
    obtain ⟨t, ht⟩ := div
    exact exists_twist_branch_two g _ _ C t hc ht
  choose h hh using rep
  exact ⟨π, h, hh⟩

/-! ### Covariance of the fractional shifts -/

private theorem integral_commutation_two {r : ℕ} (hr : 0 < r) {u v : ℤ} {g h G H : SL(2, ℤ)}
    (br : IsTwistBranchTwo r u v g h) (rg : DilationRel r g G) (rh : DilationRel r h H) :
    T^(2*u) * G = H * T^(2*v) := by
  have en (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A i j) br.commutes
  have e00 := en 0 0
  have e01 := en 0 1
  have e11 := en 1 1
  simp [clearedTranslationTwo, Matrix.mul_apply, Fin.sum_univ_two, rg.2.2.1, rh.2.2.1] at e00 e01 e11
  have nr : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Subtype.ext
  change (T ^ (2*u) : SL(2, ℤ)).val * G.val = H.val * (T ^ (2*v) : SL(2, ℤ)).val
  rw [coe_T_zpow, coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rg.1, rg.2.1, rg.2.2.2, rh.1, rh.2.1, rh.2.2.2]
  · apply mul_left_cancel₀ nr
    linear_combination e00
  · linear_combination e01
  · exact mul_left_cancel₀ nr (rg.2.2.1.symm.trans (br.lowerLeft.symm.trans rh.2.2.1))
  · apply mul_left_cancel₀ nr
    linear_combination e11

/-- Pulling a translated function back by `γ` is the translated pullback by its branch. -/
theorem IsTwistBranchTwo.slash_shift {r : ℕ} (hr : 0 < r) {u v : ℤ} {g h : SL(2, ℤ)}
    (br : IsTwistBranchTwo r u v g h) (cg : g ∈ Gamma0 r) (x : tower) :
    modularSlash g (fractionalShift hr (2*u) x) = fractionalShift hr (2*v) (modularSlash h x) := by
  have ch : h ∈ Gamma0 r := Gamma0_mem.mpr (br.lowerLeft ▸ Gamma0_mem.mp cg)
  have member {a : SL(2, ℤ)} (mem : a ∈ Gamma0 r) : a ∈ Gamma0 (r*1) := by simpa using mem
  obtain ⟨G, ⟨_, rg⟩, _⟩ := dilation_existsUnique (M := 1) hr g (member cg)
  obtain ⟨H, ⟨_, rh⟩, _⟩ := dilation_existsUnique (M := 1) hr h (member ch)
  apply (towerDivide hr).injective
  rw [divide_slash hr rg, divide_fractionalShift, divide_fractionalShift, divide_slash hr rh,
    ← modularSlash_mul, ← modularSlash_mul, integral_commutation_two hr br rg rh]

/-! ### Comparing a branch with integral translations -/

/-- Integral translation by `2u` in `Γ₀(M) ∩ Γ⁰(2)`. -/
def doubleShift (M : ℕ) (u : ℤ) : descentSubgroup M 2 :=
  ⟨T ^ (2*u), by
    constructor
    · apply Gamma0_mem.mpr
      simp [coe_T_zpow]
    · change (((T ^ (2*u) : SL(2, ℤ)).val 0 1 : ℤ) : ZMod 2) = 0
      simp [coe_T_zpow, show (2 : ZMod 2) = 0 by decide]⟩

def integralBranchTwo {M : ℕ} (g : descentSubgroup M 2) (u v t : ℤ) : descentSubgroup M 2 :=
  doubleShift M (u*t) * g * (doubleShift M (v*t))⁻¹

private abbrev reduce (n : ℕ) := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod n))

private theorem cleared_mod_two {n r : ℕ} (u t : ℤ) (inverse : (r : ZMod n) * (t : ZMod n) = 1) :
    (Int.castRingHom (ZMod n)).mapMatrix (clearedTranslationTwo r u) =
      (r : ZMod n) • (reduce n (T ^ (2 * (u*t)))).val := by
  ext i j
  change (((clearedTranslationTwo r u) i j : ℤ) : ZMod n) =
    (r : ZMod n) * ((((T ^ (2 * (u*t)) : SL(2, ℤ)).val i j) : ℤ) : ZMod n)
  rw [coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [clearedTranslationTwo]
  linear_combination -2 * (u : ZMod n) * inverse

theorem IsTwistBranchTwo.reduce_eq {M n r : ℕ} {u v : ℤ} {g h : descentSubgroup M 2}
    (br : IsTwistBranchTwo r u v g.val h.val) {t : ℤ} (inverse : (r : ZMod n) * (t : ZMod n) = 1) :
    reduce n h.val = reduce n (integralBranchTwo g u v t).val := by
  let φ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod n) :=
    (Int.castRingHom (ZMod n)).mapMatrix
  have eqn := congrArg φ br.commutes
  rw [map_mul, map_mul] at eqn
  change (Int.castRingHom (ZMod n)).mapMatrix (clearedTranslationTwo r u) * (reduce n g.val).val =
    (reduce n h.val).val * (Int.castRingHom (ZMod n)).mapMatrix (clearedTranslationTwo r v) at eqn
  rw [cleared_mod_two u t inverse, cleared_mod_two v t inverse, Matrix.smul_mul, Matrix.mul_smul] at eqn
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod n) ↦ (t : ZMod n) • A) eqn
  rw [smul_smul, smul_smul, mul_comm (t : ZMod n), inverse, one_smul, one_smul] at e
  have eqg : reduce n (T ^ (2*(u*t))) * reduce n g.val = reduce n h.val * reduce n (T ^ (2*(v*t))) :=
    Subtype.ext e
  change reduce n h.val = reduce n (T ^ (2*(u*t)) * g.val * (T ^ (2*(v*t)))⁻¹)
  rw [map_mul, map_mul, map_inv, eqg, mul_inv_cancel_right]

private theorem integral_entries_two {M r : ℕ} (g : descentSubgroup M 2) (u v t : ℤ)
    (lower : (g.val 1 0 : ZMod r) = 0) :
    let w := integralBranchTwo g u v t
    (w.val 0 0 : ZMod r) = (g.val 0 0 : ZMod r) ∧
      (w.val 1 0 : ZMod r) = 0 ∧ (w.val 1 1 : ZMod r) = (g.val 1 1 : ZMod r) := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have mat : g.val.val = !![a, b; c, d] := g.val.val.eta_fin_two
  change (c : ZMod r) = 0 at lower
  let w := T ^ (2*(u*t)) * g.val * (T ^ (2*(v*t)))⁻¹
  change (w.val 0 0 : ZMod r) = (a : ZMod r) ∧
    (w.val 1 0 : ZMod r) = 0 ∧ (w.val 1 1 : ZMod r) = (d : ZMod r)
  simp [w, ← _root_.zpow_neg, coe_T_zpow, mat, lower]

private theorem unipotent_ratio_two {r : ℕ} {g h : SL(2, ℤ)} (gc : (g 1 0 : ZMod r) = 0)
    (hc : (h 1 0 : ZMod r) = 0) (a : (g 0 0 : ZMod r) = (h 0 0 : ZMod r))
    (d : (g 1 1 : ZMod r) = (h 1 1 : ZMod r)) : (g * h⁻¹)^r ∈ Gamma r := by
  have det := congrArg (Int.cast (R := ZMod r)) ((det_fin_two h.val).symm.trans h.property)
  have ad : (h 0 0 : ZMod r) * (h 1 1 : ZMod r) = 1 := by simpa [hc] using det
  have prod : (g * h⁻¹).val = g.val * !![h 1 1, -h 0 1; -h 1 0, h 0 0] := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    rfl
  have entry (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ (A i j : ZMod r)) prod
  apply unipotent_pow_mem
  · exact (entry 0 0).trans (by simp [Matrix.mul_apply, Fin.sum_univ_two, hc, a, ad])
  · exact (entry 1 0).trans (by simp [Matrix.mul_apply, Fin.sum_univ_two, gc, hc])
  · exact (entry 1 1).trans (by simp [Matrix.mul_apply, Fin.sum_univ_two, gc, d, mul_comm, ad])

/-- A congruence character of two-power order kills an element that is trivial away from
`r` in its period and upper unipotent modulo `r`. -/
theorem dyadic_eq_one_of_unipotent {H : Subgroup SL(2, ℤ)} {m r : ℕ} (hm : 0 < m)
    (prime : r.Prime) (odd : r ≠ 2) (χ : H →* Mu)
    (period : ∀ g : H, g.val ∈ Gamma m → χ g = 1) (g : H)
    (off : g.val ∈ Gamma (ordCompl[r] m)) (unip : g.val ^ r ∈ Gamma r) : χ g = 1 := by
  let e := m.factorization r
  have cop := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl prime hm.ne')
  have hr : (g ^ (r ^ e)).val ∈ Gamma (r ^ e) := pow_mem_principal_pow unip e
  have hn := (Gamma (ordCompl[r] m)).pow_mem off (r ^ e)
  have both := mem_principal_mul (cop.pow_left e) hr hn
  have split : r ^ e * ordCompl[r] m = m := Nat.ordProj_mul_ordCompl_eq_self m r
  rw [split] at both
  have kill := period (g ^ (r ^ e)) both
  rw [map_pow] at kill
  obtain ⟨j, hj⟩ := mu_is_two_group (χ g)
  have c2 : Nat.Coprime (2^j) (r^e) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm odd))
  have o1 : orderOf (χ g) ∣ 2^j := orderOf_dvd_of_pow_eq_one hj
  have o2 : orderOf (χ g) ∣ r^e := orderOf_dvd_of_pow_eq_one kill
  have : orderOf (χ g) = 1 := Nat.dvd_one.mp (by
    have := Nat.dvd_gcd o1 o2
    rwa [c2.gcd_eq_one] at this)
  exact orderOf_eq_one_iff.mp this

theorem IsTwistBranchTwo.character_eq {M m r : ℕ} (hm : 0 < m) (prime : r.Prime)
    (odd : r ≠ 2) (χ : descentSubgroup M 2 →* Mu)
    (period : ∀ g : descentSubgroup M 2, g.val ∈ Gamma m → χ g = 1)
    {u v t : ℤ} {g h : descentSubgroup M 2} (br : IsTwistBranchTwo r u v g.val h.val)
    (lower : (g.val 1 0 : ZMod r) = 0) (inverse : (r : ZMod (ordCompl[r] m)) * (t : ZMod (ordCompl[r] m)) = 1) :
    χ h = χ (integralBranchTwo g u v t) := by
  let w := integralBranchTwo g u v t
  have one := dyadic_eq_one_of_unipotent hm prime odd χ period (h * w⁻¹) (by
      apply Gamma_mem'.mpr
      change reduce (ordCompl[r] m) (h.val * w.val⁻¹) = 1
      rw [map_mul, map_inv, br.reduce_eq inverse, mul_inv_cancel])
    (by
      obtain ⟨a, c, d⟩ := integral_entries_two g u v t lower
      exact unipotent_ratio_two (br.lowerLeft ▸ lower) c (br.upperLeft.trans a.symm)
        (br.lowerRight.trans d.symm))
  rwa [map_mul, map_inv, mul_inv_eq_one] at one

/-- Paper, Lemma idx2, (twK): the product of the character values on the branches is `χ(γ)^r`. -/
theorem twist_character_product_two {M r : ℕ} [Fact r.Prime] (odd : r ≠ 2) (level : r^2 ∣ M)
    (χ : descentSubgroup M 2 →* Mu)
    (period : ∃ m : ℕ+, ∀ g : descentSubgroup M 2, g.val ∈ Gamma m → χ g = 1)
    (g : descentSubgroup M 2) (π : Equiv.Perm (ZMod r)) (h : ZMod r → descentSubgroup M 2)
    (branch : ∀ j, IsTwistBranchTwo r j.val (π j).val g.val (h j).val) :
    ∏ j, χ (h j) = χ g ^ r := by
  classical
  have prime : r.Prime := Fact.out
  obtain ⟨m, hm⟩ := period
  let n := ordCompl[r] (m : ℕ)
  have cop : r.Coprime n := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl prime m.property.ne')
  let z := ZMod.unitOfCoprime r cop
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (↑z⁻¹ : ZMod n)
  have inverse : (r : ZMod n) * (t : ZMod n) = 1 := by
    rw [ht, ← ZMod.coe_unitOfCoprime r cop]
    exact z.mul_inv
  have lower : (g.val 1 0 : ZMod r) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have dv := (dvd_pow_self r (by decide : 2 ≠ 0)).trans level
    exact (show (r : ℤ) ∣ (M : ℤ) by exact_mod_cast dv).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1))
  let a (j : ZMod r) := χ (doubleShift M (j.val * t))
  have val (j : ZMod r) : χ (h j) = a j * χ g * (a (π j))⁻¹ := by
    rw [(branch j).character_eq m.property prime odd χ hm (t := t) lower inverse]
    simp [integralBranchTwo, a]
  simp_rw [val]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Equiv.prod_comp π a]
  simp [mul_comm]

/-- The product of the `r` translates by `2j/r` of an eigenfunction is an eigenfunction. -/
theorem slashEigen_twistProduct {M r : ℕ} [Fact r.Prime] (odd : r ≠ 2) (level : r^2 ∣ M)
    {y : tower} (ny : y ≠ 0) {χ : descentSubgroup M 2 →* Mu} (law : SlashEigen _ y χ) :
    SlashEigen _ (twistProduct (Fact.out (p := r.Prime)).pos 2 y) (χ^r) := by
  classical
  let hr := (Fact.out (p := r.Prime)).pos
  intro g
  obtain ⟨π, h, branch⟩ := twist_branches_two Fact.out level g
  have product := twist_character_product_two odd level χ (slashEigen_period ny law) g π h branch
  have mem : g.val ∈ Gamma0 r := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have dv := (dvd_pow_self r (by decide : 2 ≠ 0)).trans level
    exact (show (r : ℤ) ∣ (M : ℤ) by exact_mod_cast dv).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1))
  let f (j : ZMod r) := fractionalShift hr (2*j.val) y
  have shiftMu (j : ZMod r) (b : Mu) : fractionalShift hr (2*j.val) (towerMu b).val = (towerMu b).val := by
    apply (towerDivide hr).injective
    rw [divide_fractionalShift]
    have dm : towerDivide hr (towerMu b).val = (towerMu b).val := towerDivide_constant hr b
    rw [dm, slash_towerMu]
  have term (j : ZMod r) : modularSlash g.val (f j) = (towerMu (χ (h j))).val * f (π j) := by
    change modularSlash g.val (fractionalShift hr (2*j.val) y) = _
    rw [(branch j).slash_shift hr mem, law (h j), map_mul, shiftMu]
  change modularSlash g.val (∏ j, f j) = (towerMu ((χ g)^r)).val * ∏ j, f j
  rw [map_prod]
  simp_rw [term]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp π f, ← product, map_prod, ← Units.coe_prod]

end OggCES.J0.DyadicCharacter
