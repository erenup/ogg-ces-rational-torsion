import OggCES.CubicDescentSubgroup
import Mathlib.Data.ZMod.Units

/-! # Diagonal residues in Γ₀(M) ∩ Γ⁰(r) -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceSubgroup Matrix
open scoped MatrixGroups

/-- A diagonal unit residue of any finite modulus lifts to the integral
descent subgroup, with both off-diagonal entries zero at that modulus. -/
theorem lift_diagonal_residue {M r n : ℕ} (mp : 0<M) (rp : 0<r) (np : 0<n) (v : (ZMod n)ˣ) :
    ∃ g : descentSubgroup M r, (g.val 0 0 : ZMod n) = ↑v⁻¹ ∧ (g.val 0 1 : ZMod n) = 0 ∧
      (g.val 1 0 : ZMod n) = 0 ∧ (g.val 1 1 : ZMod n) = ↑v := by
  let t := (r*n)*(n*M)
  let _ : NeZero t := ⟨(Nat.mul_pos (Nat.mul_pos rp np) (Nat.mul_pos np mp)).ne'⟩
  have dv : n ∣ t := (dvd_mul_left n r).trans (dvd_mul_right (r*n) (n*M))
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective dv v
  let a : ℤ := (↑u⁻¹ : ZMod t).val
  let d : ℤ := (u.val : ZMod t).val
  have at_mod : (a:ZMod t) = ↑u⁻¹ := by simp [a]
  have dt_mod : (d:ZMod t) = ↑u := by simp [d]
  have da : (t:ℤ) ∣ a*d-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_one,at_mod,dt_mod,Units.inv_mul,sub_self])
  obtain ⟨b,hb⟩ := da
  let g : SL(2,ℤ) := ⟨!![a,(r:ℤ)*n*b; (n:ℤ)*M,d],by
    rw [Matrix.det_fin_two_of]
    change a * d - 1 = ((r*n)*(n*M):ℕ)*b at hb
    push_cast at hb
    linear_combination hb⟩
  have mem : g ∈ descentSubgroup M r := by
    constructor
    · apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact dvd_mul_left (M:ℤ) n
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact dvd_mul_of_dvd_left (dvd_mul_right (r:ℤ) n) b
  have red (e : (ZMod t)ˣ) : (((e.val.val:ℕ):ℤ):ZMod n) = (ZMod.unitsMap dv e).val := by
    change (((e.val.val:ℕ):ℤ):ZMod n) = ZMod.castHom dv (ZMod n) e.val
    rw [← ZMod.natCast_zmod_val e.val,map_natCast]
    simp
  refine ⟨⟨g,mem⟩,?_,?_,?_,?_⟩
  · change (a:ZMod n) = _
    rw [show (a:ZMod n) = _ from red u⁻¹,map_inv,hu]
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_of_dvd_left (dvd_mul_left (n:ℤ) r) b)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right (n:ℤ) M)
  · exact (red u).trans (congrArg Units.val hu)

end OggCES.J0.CubicDescent
