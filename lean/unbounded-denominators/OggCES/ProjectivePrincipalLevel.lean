module

public import OggCES.WohlfahrtWidth

/-! The square of a matrix that fixes every conjugate Γ₀(N)-coset
is trivial modulo N. This works over ℤ/Nℤ including composite N. -/
@[expose] public section
namespace OggCES.J0.CongruenceFourier
open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

theorem gammaZeroCore_antitone {m n : ℕ} (h : m ∣ n) :
    (Gamma0 n).normalCore ≤ (Gamma0 m).normalCore := by
  apply Subgroup.normalCore_mono
  intro g hg
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
  exact (Int.natCast_dvd_natCast.mpr h).trans hg

theorem gammaZeroCore_entries {n : ℕ} {g : SL(2,ℤ)} (h : g ∈ (Gamma0 n).normalCore) :
    (g 0 1 : ZMod n) = 0 ∧ (g 1 0 : ZMod n) = 0 ∧ (g 0 0 : ZMod n) = (g 1 1 : ZMod n) := by
  let l : SL(2,ℤ) := ⟨!![1,0;1,1], by decide⟩
  have c := Gamma0_mem.mp ((Gamma0 n).normalCore_le h)
  have b' := Gamma0_mem.mp (h S)
  have diag := Gamma0_mem.mp (h l)
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl S] at b'
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl l] at diag
  change (((!![0,-1;1,0] * g.val * !![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) 1 0) : ZMod n) = 0 at b'
  change (((!![1,0;1,1] * g.val * !![1,0;-1,1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0) : ZMod n) = 0 at diag
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at b' diag
  simp at b' diag
  have b : (g 0 1 : ZMod n) = 0 := by simpa using b'
  have e : (g 0 0 : ZMod n) = (g 1 1 : ZMod n) := by linear_combination diag - c + b
  exact ⟨b,c,e⟩

theorem gammaZeroCore_square {n : ℕ} {g : SL(2,ℤ)} (h : g ∈ (Gamma0 n).normalCore) :
    g^2 ∈ Gamma n := by
  obtain ⟨b,c,e⟩ := gammaZeroCore_entries h
  have det := congrArg (Int.cast (R := ZMod n)) ((Matrix.det_fin_two g.val).symm.trans g.property)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one] at det
  rw [b,zero_mul,sub_zero,e] at det
  rw [Gamma_mem, pow_two]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
  simp [b,c,e,det]

end OggCES.J0.CongruenceFourier

