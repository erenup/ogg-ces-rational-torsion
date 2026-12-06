import OggCES.GammaOneCuspPoleWidth

/-! # The explicit pole order of j on X₁(N) for N ≥ 5 -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup ModularGroup
open scoped MatrixGroups

private theorem parabolic_entries (g : SL(2,ℤ)) (k : ℕ) :
    (g*T^k*g⁻¹) 0 0 = 1 - g 0 0*((k:ℤ)*g 1 0) ∧
    (g*T^k*g⁻¹) 1 1 = 1 + g 0 0*((k:ℤ)*g 1 0) ∧
    (g*T^k*g⁻¹) 1 0 = -(g 1 0*((k:ℤ)*g 1 0)) := by
  have det := (Matrix.det_fin_two g.val).symm.trans g.property
  rw [← zpow_natCast]
  simp only [Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow,Matrix.SpecialLinearGroup.coe_inv]
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · linear_combination det
  constructor
  · linear_combination det
  · ring

/-- For N ≥ 5 the signed congruence condition for the cusp parabolic reduces
to the single divisibility N ∣ k c, where c is the lower entry of the first column. -/
theorem parabolic_mem_iff_dvd_lower (N : ℕ) (large : 5 ≤ N) (g : SL(2,ℤ)) (k : ℕ) :
    g*T^k*g⁻¹ ∈ projectiveGammaOne N ↔ (N:ℤ) ∣ (k:ℤ)*g 1 0 := by
  let A := g*T^k*g⁻¹
  let a : ZMod N := g 0 0
  let b : ZMod N := g 0 1
  let c : ZMod N := g 1 0
  let d : ZMod N := g 1 1
  let w : ZMod N := k*c
  have castW : (((k:ℤ)*g 1 0 : ℤ) : ZMod N) = w := by simp [w,c]
  have det : a*d-b*c = 1 := by
    have eqn := congrArg (fun z : ℤ ↦ (z : ZMod N)) ((Matrix.det_fin_two g.val).symm.trans g.property)
    simpa only [a,b,c,d,Int.cast_sub,Int.cast_mul,Int.cast_one] using eqn
  obtain ⟨i,j,l⟩ := parabolic_entries g k
  have U : (A 0 0 : ZMod N) = 1-a*w := by rw [show A 0 0 = _ from i,Int.cast_sub,Int.cast_one,Int.cast_mul,castW]
  have V : (A 1 1 : ZMod N) = 1+a*w := by rw [show A 1 1 = _ from j,Int.cast_add,Int.cast_one,Int.cast_mul,castW]
  have L : (A 1 0 : ZMod N) = -(c*w) := by rw [show A 1 0 = _ from l,Int.cast_neg,Int.cast_mul,castW]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,castW]
  change A ∈ projectiveGammaOne N ↔ w = 0
  rw [mem_sup_negative]
  constructor
  · rintro (good|neg)
    · obtain ⟨up,_,lo⟩ := (Gamma1_mem N A).mp good
      rw [U] at up
      rw [L] at lo
      linear_combination -d*up + b*lo - w*det
    · obtain ⟨up,dn,_⟩ := (Gamma1_mem N (-A)).mp neg
      change ((-(A 0 0):ℤ):ZMod N)=1 at up
      change ((-(A 1 1):ℤ):ZMod N)=1 at dn
      rw [Int.cast_neg,U] at up
      rw [Int.cast_neg,V] at dn
      have four : (4:ZMod N) = 0 := by linear_combination -up-dn
      have divides : N ∣ 4 := (ZMod.natCast_eq_zero_iff 4 N).mp four
      exact ((Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < N)) divides).elim
  · intro zero
    exact Or.inl ((Gamma1_mem N A).mpr (by simp [U,V,L,zero]))

/-- At every actual cusp g∞ with first column (a,c), the multiplicity of
the pole of j is N/gcd(N,|c|). -/
theorem fourierCusp_poleMultiplicity {N : ℕ} [NeZero N] (large : 5 ≤ N) (g : SL(2,ℤ)) :
    poleMultiplicity N ⟨fourierCuspPlace N g,fourierCuspPlace_pole N g⟩ = N / N.gcd (g 1 0).natAbs := by
  let G := N.gcd (g 1 0).natAbs
  have positive : 0 < G := Nat.gcd_pos_of_pos_left _ (NeZero.pos N)
  have iff_dvd (k : ℕ) : poleMultiplicity N ⟨fourierCuspPlace N g,fourierCuspPlace_pole N g⟩ ∣ k ↔ N / G ∣ k := by
    rw [cuspPole_dvd_iff_parabolic,parabolic_mem_iff_dvd_lower N large,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      ← Nat.dvd_mul_gcd_iff_dvd_mul]
    change N ∣ k*G ↔ N/G ∣ k
    calc
      _ ↔ (N/G)*G ∣ k*G := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
      _ ↔ _ := Nat.mul_dvd_mul_iff_right positive
  exact Nat.dvd_antisymm ((iff_dvd _).mpr dvd_rfl) ((iff_dvd _).mp dvd_rfl)

end OggCES.J1.Cuspidal

