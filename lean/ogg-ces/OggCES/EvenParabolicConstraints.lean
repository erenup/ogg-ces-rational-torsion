import OggCES.EvenEtaMultipliers

/-! # Parabolic constraints on two-primary congruence characters at every level

For a two-primary congruence character `χ` of `Γ₀(N)`:
* conjugation by an integral lift of `diag(t, t⁻¹)` gives `χ(T)⁸ = χ(L)⁸ = 1`,
  where `L = (1 0; N 1)`;
* if `N = 2M` with `M` odd, a lift of the elliptic element `(1 -1; 2 -1)` of `Γ₀(2)`
  that is trivial at the odd part of the period gives `(χ(L)·χ(T)^{-M})⁴ = 1`
  (the value of `χ` on that elliptic element has order dividing four). -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

private theorem lower_val (N : ℕ) (k : ℤ) :
    ((lowerGenerator N ^ k : Gamma0 N) : SL(2,ℤ)).val = !![1, 0; (N:ℤ)*k, 1] := by
  have h : lowerGenerator N ^ k = lowerUnipotent N (Multiplicative.ofAdd k) := by
    rw [lowerGenerator, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  rw [h]
  rfl

private theorem translation_val (N : ℕ) (k : ℤ) :
    ((translation N ^ k : Gamma0 N) : SL(2,ℤ)).val = !![1, k; 0, 1] := by
  change ((T ^ k : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
  exact coe_T_zpow k

private theorem reduce_entry {N m : ℕ} (g : Gamma0 N) (i j : Fin 2) :
    (reduceOn N m g) i j = ((g.val i j : ℤ) : ZMod m) := rfl

/-- Conjugation by a lift of `diag(t, t⁻¹)` raises both parabolic values to the power `t²`. -/
theorem diagonal_parabolic_relation {N m : ℕ} {G : Type*} [CommGroup G] (χ : Gamma0 N →* G)
    (per : CongruenceAt m χ) (t : ℤ) (cop : IsCoprime t ((m:ℤ)*((m:ℤ)*N))) :
    χ (translation N) ^ (t^2) = χ (translation N) ∧
      χ (lowerGenerator N) ^ (t^2) = χ (lowerGenerator N) := by
  obtain ⟨a, b, h⟩ := cop
  let A : SL(2,ℤ) := ⟨!![t, -((m:ℤ)*b); (m:ℤ)*N, a], by
    rw [Matrix.det_fin_two_of]; linear_combination h⟩
  have hA : A ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (((m:ℤ)*N : ℤ) : ZMod N) = 0
    push_cast
    simp
  let g : Gamma0 N := ⟨A, hA⟩
  have hat : (a : ZMod m) * t = 1 := by
    have e := congrArg (fun x : ℤ ↦ (x : ZMod m)) h
    simpa using e
  have key1 : reduceOn N m (g * translation N * g⁻¹) = reduceOn N m (translation N ^ (t^2)) := by
    ext i j
    rw [reduce_entry, reduce_entry, translation_val]
    change ((A * T * A⁻¹ : SL(2,ℤ)) i j : ZMod m) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have hA' : A.val = !![t, -((m:ℤ)*b); (m:ℤ)*N, a] := rfl
    rw [hA', ModularGroup.coe_T]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hat | ring
  have key2 : reduceOn N m (g⁻¹ * lowerGenerator N * g) = reduceOn N m (lowerGenerator N ^ (t^2)) := by
    ext i j
    rw [reduce_entry, reduce_entry, lower_val]
    change ((A⁻¹ * (lowerGenerator N : SL(2,ℤ)) * A : SL(2,ℤ)) i j : ZMod m) = _
    have hl : ((lowerGenerator N : Gamma0 N) : SL(2,ℤ)).val = !![1, 0; (N:ℤ), 1] := by
      simpa using lower_val N 1
    have hA' : A.val = !![t, -((m:ℤ)*b); (m:ℤ)*N, a] := rfl
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hl, hA']
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hat | ring
  have e1 := per.eq_of_reduce_eq key1
  have e2 := per.eq_of_reduce_eq key2
  constructor
  · rw [← map_zpow, ← e1, map_mul, map_mul, map_inv, mul_comm (χ g), mul_inv_cancel_right]
  · rw [← map_zpow, ← e2, map_mul, map_mul, map_inv, mul_comm (χ g)⁻¹, inv_mul_cancel_right]

private theorem eighth_of_power {G : Type*} [Group G] {x : G} {k : ℕ} (hk : x^(2^k) = 1)
    {s : ℕ} (os : Odd s) (hs : x^(8*s) = 1) : x^8 = 1 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  have h2 := orderOf_dvd_of_pow_eq_one hs
  rw [hj] at h2
  have cop : Nat.Coprime (2^j) s := (os.coprime_two_right.pow_right j).symm
  have h3 : 2^j ∣ 8 := cop.dvd_of_dvd_mul_right h2
  exact orderOf_dvd_iff_pow_eq_one.mp (hj ▸ h3)

/-- Two-primary congruence characters have parabolic values of order dividing eight. -/
theorem parabolic_eighth {N m k : ℕ} {G : Type*} [CommGroup G] (np : 0 < N) (mp : 0 < m)
    (χ : Gamma0 N →* G) (per : CongruenceAt m χ) (kill : ∀ g, χ g ^ (2^k) = 1) :
    χ (translation N) ^ 8 = 1 ∧ χ (lowerGenerator N) ^ 8 = 1 := by
  have Pp : 0 < m*(m*N) := by positivity
  obtain ⟨e, b, ob, hP⟩ := Nat.exists_eq_two_pow_mul_odd Pp.ne'
  have cop8 : Nat.Coprime 8 b := (ob.coprime_two_right.pow_right 3).symm
  obtain ⟨t, h8, hb⟩ := Nat.chineseRemainder cop8 3 1
  have tmod : t % 8 = 3 := h8
  have todd : Odd t := by rw [Nat.odd_iff]; omega
  have ct : Nat.Coprime t (m*(m*N)) := by
    rw [hP]
    apply Nat.Coprime.mul_right (todd.coprime_two_right.pow_right e)
    have := Nat.ModEq.gcd_eq hb
    rw [Nat.Coprime, this]
    simp
  have cop : IsCoprime (t:ℤ) ((m:ℤ)*((m:ℤ)*N)) := by
    have := Nat.isCoprime_iff_coprime.mpr ct
    simpa using this
  obtain ⟨r1, r2⟩ := diagonal_parabolic_relation χ per (t:ℤ) cop
  obtain ⟨q, hq⟩ : ∃ q, t = 8*q+3 := ⟨t/8, by omega⟩
  have sq : t^2 = 8*(8*q^2+6*q+1) + 1 := by rw [hq]; ring
  have os : Odd (8*q^2+6*q+1) := ⟨4*q^2+3*q, by ring⟩
  have conv {x : G} (h : x ^ ((t:ℤ)^2) = x) : x^(8*(8*q^2+6*q+1)) = 1 := by
    have h' : x^(t^2) = x := by exact_mod_cast h
    rw [sq, pow_succ] at h'
    exact mul_eq_right.mp h'
  exact ⟨eighth_of_power (kill _) os (conv r1), eighth_of_power (kill _) os (conv r2)⟩

private theorem reduce_eq_of_coprime {N a b : ℕ} (cop : a.Coprime b) {g h : Gamma0 N}
    (x : reduceOn N a g = reduceOn N a h) (y : reduceOn N b g = reduceOn N b h) :
    reduceOn N (a*b) g = reduceOn N (a*b) h := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have div {n : ℕ} (e : reduceOn N n g = reduceOn N n h) : (n:ℤ) ∣ g.val i j - h.val i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact congrArg (fun z : SL(2,ZMod n) ↦ z i j) e
  change (g.val i j : ZMod (a*b)) = (h.val i j : ZMod (a*b))
  apply sub_eq_zero.mp
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  exact cop.isCoprime.mul_dvd (div x) (div y)

/-- At level `2M`, `M` odd, the value at the lower generator differs from the `M`-th
power of the value at `T` by a fourth root of unity. -/
theorem level_two_odd_relation {M m k : ℕ} {G : Type*} [CommGroup G] (Mp : 0 < M) (oddM : Odd M)
    (mp : 0 < m) (χ : Gamma0 (2*M) →* G) (per : CongruenceAt m χ) (kill : ∀ g, χ g ^ (2^k) = 1) :
    (χ (lowerGenerator (2*M)) * (χ (translation (2*M)) ^ M)⁻¹) ^ 4 = 1 := by
  have per' : CongruenceAt (8*m) χ := fun g hg ↦ per g (TraceCongruence.gamma_anti (dvd_mul_left m 8) hg)
  obtain ⟨eT, eL⟩ := parabolic_eighth (by omega) mp χ per kill
  obtain ⟨e, b, ob, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show 8*m ≠ 0 by omega)
  have e3 : 3 ≤ e := by
    have h8 : 2^3 ∣ 2^e * b := hm ▸ dvd_mul_right 8 m
    have := (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left 3 (ob.coprime_two_right).symm) h8)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp this
  have cop : Nat.Coprime (2^e) b := (ob.coprime_two_right.pow_right e).symm
  obtain ⟨x, hx1, hx0⟩ := Nat.chineseRemainder cop 1 0
  have Mcop : Nat.Coprime M (2^e) := oddM.coprime_two_right.pow_right e
  let u : ZMod (2^e) := ((ZMod.unitOfCoprime M Mcop)⁻¹ : (ZMod (2^e))ˣ)
  have hu : (M : ZMod (2^e)) * u = 1 := by
    have := (ZMod.unitOfCoprime M Mcop).mul_inv
    simpa [u, ZMod.coe_unitOfCoprime] using congrArg Units.val this
  obtain ⟨y, hy1, hy0⟩ := Nat.chineseRemainder cop u.val 0
  let R : Gamma0 (2*M) := lowerGenerator (2*M) ^ (y:ℤ) * (translation (2*M) ^ (x:ℤ))⁻¹
  have Rval : (R : SL(2,ℤ)).val = !![1, -(x:ℤ); 2*M*y, 1 - 2*M*x*y] := by
    change ((lowerGenerator (2*M) ^ (y:ℤ) : Gamma0 (2*M)) : SL(2,ℤ)).val *
      ((((translation (2*M) ^ (x:ℤ))⁻¹ : Gamma0 (2*M)) : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [lower_val, show (((translation (2*M) ^ (x:ℤ))⁻¹ : Gamma0 (2*M)) : SL(2,ℤ)) =
      ((translation (2*M) ^ (-(x:ℤ)) : Gamma0 (2*M)) : SL(2,ℤ)) by rw [_root_.zpow_neg], translation_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
  have hxN : (x : ZMod (2^e)) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff x 1 (2^e)).mpr hx1
  have hyN : (y : ZMod (2^e)) = u := by
    have := (ZMod.natCast_eq_natCast_iff y u.val (2^e)).mpr hy1
    rwa [ZMod.natCast_zmod_val] at this
  have hMy : (M : ZMod (2^e)) * y = 1 := by rw [hyN, hu]
  have two : reduceOn (2*M) (2^e) (R^4) = reduceOn (2*M) (2^e) 1 := by
    have red : (reduceOn (2*M) (2^e) R : Matrix (Fin 2) (Fin 2) (ZMod (2^e))) = !![1, -1; 2, -1] := by
      ext i j
      rw [show (reduceOn (2*M) (2^e) R) i j = (((R : SL(2,ℤ)) i j : ℤ) : ZMod (2^e)) from rfl, Rval]
      fin_cases i <;> fin_cases j <;> simp <;>
        first | (rw [hxN]; done) | linear_combination 2*hMy | linear_combination (-2*(x:ZMod (2^e)))*hMy + (-2)*hxN
    rw [map_pow, map_one]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_pow, red]
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have odd : reduceOn (2*M) b (R^4) = reduceOn (2*M) b 1 := by
    have hx : (x : ZMod b) = 0 := by simpa using (ZMod.natCast_eq_natCast_iff x 0 b).mpr hx0
    have hy : (y : ZMod b) = 0 := by simpa using (ZMod.natCast_eq_natCast_iff y 0 b).mpr hy0
    have red : reduceOn (2*M) b R = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      rw [show (reduceOn (2*M) b R) i j = (((R : SL(2,ℤ)) i j : ℤ) : ZMod b) from rfl, Rval]
      fin_cases i <;> fin_cases j <;> simp [hx, hy]
    rw [map_pow, red, one_pow, map_one]
  have eq := per'.eq_of_reduce_eq (g := R^4) (h := 1) (hm ▸ reduce_eq_of_coprime cop two odd)
  rw [map_pow, map_one] at eq
  -- reduce the exponents modulo eight
  have x8 : x % 8 = 1 := by
    have := Nat.ModEq.of_dvd (pow_dvd_pow 2 e3) hx1
    exact this
  have My8 : (M*y) % 8 = 1 := by
    have h1 : ((M*y : ℕ) : ZMod (2^e)) = ((1:ℕ) : ZMod (2^e)) := by push_cast; exact hMy
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    exact Nat.ModEq.of_dvd (pow_dvd_pow 2 e3) h2
  set a := χ (translation (2*M))
  set c := χ (lowerGenerator (2*M))
  have ax : a ^ x = a := by
    rw [← Nat.mod_add_div x 8, pow_add, pow_mul, eT, one_pow, mul_one, x8, pow_one]
  have cMy : (c ^ y) ^ M = c := by
    rw [← pow_mul, mul_comm, ← Nat.mod_add_div (M*y) 8, pow_add, pow_mul, eL, one_pow, mul_one, My8, pow_one]
  have hR : χ R = c ^ y * a⁻¹ := by
    simp only [R, map_mul, map_inv, map_zpow, zpow_natCast, map_pow]
    rw [ax]
  rw [hR] at eq
  calc (c * (a ^ M)⁻¹) ^ 4 = ((c ^ y * a⁻¹) ^ M) ^ 4 := by rw [mul_pow (c^y), cMy, inv_pow]
    _ = ((c ^ y * a⁻¹) ^ 4) ^ M := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 1 := by rw [eq, one_pow]

end OggCES.J0.DyadicCharacter
