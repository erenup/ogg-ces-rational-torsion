import OggCES.GammaZeroThreeGenerators
import OggCES.CuspDegree

/-! # Generation of Γ₀(9) by its cusp stabilizers and the central sign -/

namespace OggCES.J0.CubicDescent
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

private abbrev L : SL(2, ℤ) := (lowerGenerator 3).val

private theorem lower_pow (k : ℤ) : (L^k).val = !![1, 0; 3*k, 1] := by
  have e : lowerGenerator 3 ^ k = lowerUnipotent 3 (Multiplicative.ofAdd k) := by
    rw [lowerGenerator, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  exact congrArg (fun h : Gamma0 3 ↦ h.val.val) e

/-- The conjugated translation at the cusp with representative Lᵏ, where L has lower-left entry 3. -/
private theorem conjugated_mem (k : ℤ) : L^k * T * (L^k)⁻¹ ∈ Gamma0 9 := by
  apply Gamma0_mem.mpr
  change (((((L^k).val * T.val) * ((L^k)⁻¹).val) 1 0 : ℤ) : ZMod 9) = 0
  rw [← _root_.zpow_neg, lower_pow, coe_T, lower_pow, Matrix.mul_fin_two, Matrix.mul_fin_two]
  change (((3*k*1+1*0)*1 + (3*k*1+1*1)*(3*(-k)) : ℤ) : ZMod 9) = 0
  rw [show (3*k*1+1*0)*1 + (3*k*1+1*1)*(3*(-k)) = 9*(-k^2) by ring]
  simp [show (9 : ZMod 9) = 0 by decide]

private theorem level_iff (k : ℤ) : L^k ∈ Gamma0 9 ↔ (3 : ℤ) ∣ k := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (9 : ℤ) ∣ (L^k).val 1 0 ↔ _
  rw [lower_pow]
  change (9 : ℤ) ∣ 3*k ↔ (3 : ℤ) ∣ k
  omega

private theorem parabolic_width (k : ℤ) : gammaZeroCuspWidth 9 (L^k) = 1 := by
  unfold gammaZeroCuspWidth
  rw [lower_pow]
  change 9 / Nat.gcd 9 (Int.natAbs (3*k)^2) = 1
  have dvd : 9 ∣ Int.natAbs (3*k)^2 := by
    rw [Int.natAbs_mul, mul_pow]
    exact dvd_mul_right 9 _
  rw [Nat.gcd_eq_left dvd]

private theorem decompose (K : Subgroup SL(2, ℤ)) (sign : (negativeId 3).val ∈ K)
    (trans : ∀ k : ℤ, L^k*T*(L^k)⁻¹ ∈ K) (g : Gamma0 3) : ∃ k : ℤ, g.val * (L^k)⁻¹ ∈ K := by
  have mem : g ∈ Subgroup.closure {translation 3, lowerGenerator 3, negativeId 3} := by
    rw [gammaZeroThree_generators]
    trivial
  induction mem using Subgroup.closure_induction_right with
  | one => exact ⟨0, by simp⟩
  | mul_right x _ y hy ih =>
    obtain ⟨k, hx⟩ := ih
    rcases hy with rfl | rfl | hy
    · refine ⟨k, ?_⟩
      change x.val*T*(L^k)⁻¹ ∈ K
      simpa [mul_assoc] using K.mul_mem hx (trans k)
    · refine ⟨k+1, ?_⟩
      change x.val*L*(L^(k+1))⁻¹ ∈ K
      simpa [_root_.zpow_add, mul_assoc] using hx
    · obtain rfl := Set.mem_singleton_iff.mp hy
      refine ⟨k, ?_⟩
      change x.val*(-1)*(L^k)⁻¹ ∈ K
      have e : x.val*(-1)*(L^k)⁻¹ = -1*(x.val*(L^k)⁻¹) := by simp
      rw [e]
      exact K.mul_mem sign hx
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨k, hx⟩ := ih
    rcases hy with rfl | rfl | hy
    · refine ⟨k, ?_⟩
      change x.val*T⁻¹*(L^k)⁻¹ ∈ K
      simpa [mul_assoc] using K.mul_mem hx (K.inv_mem (trans k))
    · refine ⟨k-1, ?_⟩
      change x.val*L⁻¹*(L^(k-1))⁻¹ ∈ K
      simpa [_root_.zpow_sub, mul_assoc] using hx
    · obtain rfl := Set.mem_singleton_iff.mp hy
      refine ⟨k, ?_⟩
      change x.val*(-1 : SL(2, ℤ))⁻¹*(L^k)⁻¹ ∈ K
      have e : x.val*(-1 : SL(2, ℤ))⁻¹*(L^k)⁻¹ = -1*(x.val*(L^k)⁻¹) := by simp
      rw [e]
      exact K.mul_mem sign hx

/-- Any subgroup containing the sign and the translations of least width at all cusps
of Γ₀(9) contains Γ₀(9). -/
theorem gammaZero_nine_le_of_cusp_periods (H : Subgroup SL(2, ℤ)) (sign : (-1 : SL(2, ℤ)) ∈ H)
    (parabolic : ∀ g : SL(2, ℤ), g*T^(gammaZeroCuspWidth 9 g)*g⁻¹ ∈ H) : Gamma0 9 ≤ H := by
  let K := H ⊓ Gamma0 9
  have neg : (negativeId 3).val ∈ K := ⟨sign, by change (-1 : SL(2, ℤ)) ∈ Gamma0 9; simp⟩
  have tr (k : ℤ) : L^k*T*(L^k)⁻¹ ∈ K := ⟨by simpa [parabolic_width] using parabolic (L^k), conjugated_mem k⟩
  have lower : L^(3 : ℤ) ∈ H := by
    have e : (S * T^(gammaZeroCuspWidth 9 S) * S⁻¹)⁻¹ = L^(3 : ℤ) := by decide
    exact e ▸ H.inv_mem (parabolic S)
  intro g hg
  have hg3 : g ∈ Gamma0 3 := Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((by decide : (3 : ℤ) ∣ 9).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg))))
  obtain ⟨k, h⟩ := decompose K neg tr ⟨g, hg3⟩
  change g*(L^k)⁻¹ ∈ K at h
  have mem : L^k ∈ Gamma0 9 := by
    simpa [mul_assoc] using (Gamma0 9).mul_mem ((Gamma0 9).inv_mem h.2) hg
  obtain ⟨t, ht⟩ := (level_iff k).mp mem
  have lp : L^k ∈ H := by rw [ht, _root_.zpow_mul]; exact H.zpow_mem lower t
  simpa [mul_assoc] using H.mul_mem h.1 lp

end OggCES.J0.CubicDescent

