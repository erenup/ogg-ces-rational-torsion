module

public import OggCES.CDTIharaBorel

/-!
# A diagonal sign in the prime-dilation correspondence

For primes with `n² ∣ p + 1`, an explicit pair of words in parabolic
elements gives the negative diagonal sign with both monodromy coordinates
trivial. The construction works for arbitrary finite monodromy.
-/

@[expose] public section

noncomputable section

namespace OggCES.CDT.WeakFields

open Matrix ModularGroup CongruenceSubgroup Ihara J0 J0.CongruenceFourier
open scoped MatrixGroups

private def lowerZ (x : ℤ) : SL(2, ℤ) := S * T ^ (-x) * S⁻¹

private theorem lowerZ_entries (x : ℤ) : (lowerZ x).val = !![1, 0; x, 1] := by
  change ((S.val * (T ^ (-x)).val) * (S⁻¹).val) = _
  have hs : (S⁻¹).val = !![0, 1; -1, 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    decide
  rw [coe_T_zpow, hs, coe_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem parabolic_mem {n : ℕ} {H : Subgroup SL(2, ℤ)} (width : cuspWidth H ∣ n)
    (a : ℤ) (ha : (n : ℤ) ∣ a) : T ^ a ∈ H ∧ lowerZ a ∈ H := by
  obtain ⟨v, rfl⟩ := ha
  have h (g : SL(2, ℤ)) (z : ℤ) : g * T ^ ((n : ℤ) * z) * g⁻¹ ∈ H := by
    have eqn : g * T ^ ((n : ℤ) * z) * g⁻¹ = (g * T ^ n * g⁻¹) ^ z := by
      change MulAut.conj g (T ^ ((n : ℤ) * z)) = (MulAut.conj g (T ^ n)) ^ z
      rw [_root_.zpow_mul, zpow_natCast, map_zpow]
    rw [eqn]
    exact H.zpow_mem ((width_dvd_iff H n).mp width g) z
  exact ⟨by simpa using h 1 v, by simpa [lowerZ] using h S (-v)⟩

private def firstWord (a b : ℤ) : SL(2, ℤ) :=
  lowerZ b * (T ^ a * lowerZ (-a)) * lowerZ (-b)

private def secondWord (a b : ℤ) : SL(2, ℤ) :=
  T ^ (-b) * (T ^ (-a) * lowerZ a) * T ^ b

private theorem firstWord_entries (a b : ℤ) :
    (firstWord a b).val = !![1-a^2-a*b, a; -a*(1+a*b+b^2), 1+a*b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstWord, lowerZ_entries, coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

private theorem secondWord_entries (a b : ℤ) :
    (secondWord a b).val = !![1-a^2-a*b, -a*(1+a*b+b^2); a, 1+a*b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondWord, lowerZ_entries, coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- A solution of the indicated norm equation gives the diagonal sign.
Both vertices are products of parabolics of width divisible by the level. -/
theorem edge_sign_of_norm {n p : ℕ} [Fact p.Prime] {H : Subgroup SL(2, ℤ)}
    (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    (oddHalf : Odd ((p - 1) / 2)) (double : (p - 1) / 2 * 2 = p - 1)
    (a b : ℤ) (ha : (n : ℤ) ∣ a) (hb : (n : ℤ) ∣ b) (norm : 1 + a*b + b^2 = -(p : ℤ)) :
    ∃ e : edge n p, (vertexMap false e).val ∈ H ∧ (vertexMap true e).val ∈ H ∧
      edgeDiagonal n p e = -1 := by
  have am := parabolic_mem width a ha
  have bm := parabolic_mem width b hb
  have an := parabolic_mem width (-a) (dvd_neg.mpr ha)
  have bn := parabolic_mem width (-b) (dvd_neg.mpr hb)
  have hx : firstWord a b ∈ H := H.mul_mem (H.mul_mem bm.2 (H.mul_mem am.1 an.2)) bn.2
  have hy : secondWord a b ∈ H := H.mul_mem (H.mul_mem bn.1 (H.mul_mem an.1 am.2)) bm.1
  have rel : DilationRel p (firstWord a b) (secondWord a b) := by
    change (secondWord a b).val 0 0 = (firstWord a b).val 0 0 ∧
      (secondWord a b).val 0 1 = (p : ℤ) * (firstWord a b).val 0 1 ∧
      (firstWord a b).val 1 0 = (p : ℤ) * (secondWord a b).val 1 0 ∧
      (secondWord a b).val 1 1 = (firstWord a b).val 1 1
    simp [firstWord_entries, secondWord_entries, norm, mul_comm]
  let e : edge n p := ⟨(⟨_, hH hx⟩, ⟨_, hH hy⟩), rel⟩
  let d := (p - 1) / 2
  have relation : 1 + (a : ZMod p) * b + (b : ZMod p)^2 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod p)) norm
    simpa using h
  let v : ZMod p := (edgeDiagonal n p e).val
  have vval : v = (1 - (a : ZMod p)^2 - a*b) := by
    change (((firstWord a b).val 0 0 : ℤ) : ZMod p) = _
    rw [firstWord_entries]
    change ((1 - a ^ 2 - a * b : ℤ) : ZMod p) = _
    push_cast
    rfl
  have bb : (b : ZMod p) ≠ 0 := by
    intro eqn
    simp [eqn] at relation
  have eqn : v * (b : ZMod p)^2 = -1 := by
    rw [vval]
    linear_combination (1 - (a : ZMod p) * b) * relation
  have power := congrArg (fun z : ZMod p ↦ z ^ d) eqn
  have period : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one bb
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 d, double, period, mul_one, oddHalf.neg_one_pow] at power
  refine ⟨e ^ d, H.pow_mem hx _, H.pow_mem hy _, Units.ext ?_⟩
  simpa only [map_pow, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using power

/-- At an even level the progression `p ≡ -1 mod n²` supplies the sign
for any subgroup whose cusp width divides the level. -/
theorem edge_sign_of_sq_dvd_succ {n p : ℕ} [Fact p.Prime] (even : Even n)
    (level : n ^ 2 ∣ p + 1) {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n)
    (width : cuspWidth H ∣ n) :
    ∃ e : edge n p, (vertexMap false e).val ∈ H ∧ (vertexMap true e).val ∈ H ∧
      edgeDiagonal n p e = -1 := by
  obtain ⟨j, hj⟩ := level
  have multiple : 4 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := even
    exact ⟨m ^ 2 * j, by rw [hj, hm]; ring⟩
  obtain ⟨u, hu⟩ := multiple
  have odd : Odd ((p - 1) / 2) := ⟨u - 1, by omega⟩
  have zz : (p : ℤ) + 1 = (n : ℤ) ^ 2 * j := by exact_mod_cast hj
  apply edge_sign_of_norm hH width odd (by omega) ((n : ℤ) * (-j - 1 : ℤ)) n
    (dvd_mul_right ..) (dvd_refl _)
  linear_combination zz

/-- At these primes ordinary two-coordinate independence suffices for the
full three-coordinate map whenever `(p - 1) / 2` is prime to the abelian
quotient. -/
theorem jointEdgeMap_surjective_of_sq_dvd_succ {n p : ℕ} [Fact p.Prime]
    (even : Even n) (level : n ^ 2 ∣ p + 1) (hp : ¬ p ∣ n)
    {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q)
    (hk : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1)
    (both : Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true))))
    (cop : (Nat.card (Group.Abelianization Q)).Coprime ((p - 1) / 2)) :
    Function.Surjective (jointEdgeMap (p := p) f) := by
  have odd : Odd p := by
    obtain ⟨m, hm⟩ := even
    obtain ⟨j, hj⟩ := level
    have eqn : p + 1 = 2 * (2 * m ^ 2 * j) := by rw [hj, hm]; ring
    exact ⟨2 * m ^ 2 * j - 1, by omega⟩
  apply jointEdgeMap_surjective_of_diagonal_neg_one odd hp hH width f hk both cop
  obtain ⟨e, he, he', diag⟩ := edge_sign_of_sq_dvd_succ even level hH width
  exact ⟨e, hk ⟨_, he⟩, hk ⟨_, he'⟩, diag⟩

end OggCES.CDT.WeakFields
