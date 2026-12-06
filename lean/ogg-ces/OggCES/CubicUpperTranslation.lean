import OggCES.CubicDescentEtaCharacter
import OggCES.CubicDiagonalWitness

/-! # The nonzero class (T − 1)φ_b at every level divisible by nine -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter CongruenceSubgroup ModularGroup Matrix
open scoped MatrixGroups

/-- The character (T − 1)φ_b, written multiplicatively. -/
def upperDifference {M : ℕ} (three : 3 ∣ M) : descentSubgroup M 3 →* MuThree :=
  ((phiB M).comp (conjugate three (translation M)⁻¹))/(phiB M)

theorem upperDifference_exponent {M : ℕ} (three : 3 ∣ M) (k : descentSubgroup M 3) :
    exponent (upperDifference three k) =
      ((((k.val 0 0 + k.val 0 1 - k.val 1 0 - k.val 1 1)/3 : ℤ):ZMod 3) *
        (k.val 1 0 + k.val 1 1) - ((k.val 0 1 / 3 : ℤ):ZMod 3) * k.val 1 1) := by
  let h := conjugate three (translation M)⁻¹ k
  have mat : h.val = T⁻¹*k.val*T := by
    change T⁻¹*k.val*T⁻¹⁻¹=_
    rw [inv_inv]
  have b : h.val 0 1 = k.val 0 0 + k.val 0 1 - k.val 1 0 - k.val 1 1 := by
    rw [mat]
    change ((T⁻¹.val*k.val.val)*T.val) 0 1 = _
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    change (1*k.val 0 0+(-1)*k.val 1 0)*1 + (1*k.val 0 1+(-1)*k.val 1 1)*1 = _
    ring
  have d : h.val 1 1 = k.val 1 0 + k.val 1 1 := by
    rw [mat]
    change ((T⁻¹.val*k.val.val)*T.val) 1 1 = _
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    change (0*k.val 0 0+1*k.val 1 0)*1 + (0*k.val 0 1+1*k.val 1 1)*1 = _
    ring
  change (exponentRoot.symm (phiB M h / phiB M k)).toAdd = _
  rw [map_div,toAdd_div]
  change exponent (phiB M h) - exponent (phiB M k) = _
  rw [phiB_exponent three,phiB_exponent three,b,d,Int.cast_add]

private theorem of_residue {a t : ℤ} (eqn : (a:ZMod 9) = (t:ZMod 9)) :
    ∃ k : ℤ, a=t+9*k := by
  have dv : (9:ℤ) ∣ a-t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_sub,eqn,sub_self])
  obtain ⟨k,hk⟩ := dv
  exact ⟨k,by omega⟩

/-- A lift of the diagonal (7,4) modulo nine detects the character at
all positive levels M divisible by three. -/
theorem upperDifference_detected {M : ℕ} (mp : 0<M) (three : 3 ∣ M) :
    ∃ k : descentSubgroup M 3, exponent (upperDifference three k) = 1 := by
  let v : (ZMod 9)ˣ := ⟨4,7,by decide,by decide⟩
  obtain ⟨k,ha,hb,hc,hd⟩ := lift_diagonal_residue mp (by decide : 0<3) (by decide : 0<9) v
  obtain ⟨a,ea⟩ := of_residue (t:=7) ha
  obtain ⟨b,eb⟩ := of_residue (t:=0) hb
  obtain ⟨c,ec⟩ := of_residue (t:=0) hc
  obtain ⟨d,ed⟩ := of_residue (t:=4) hd
  refine ⟨k,?_⟩
  rw [upperDifference_exponent,ea,eb,ec,ed]
  have div : ((7+9*a)+(0+9*b)-(0+9*c)-(4+9*d))/3 = 1+3*(a+b-c-d) := by omega
  have up : (0+9*b)/3 = 3*b := by omega
  rw [div,up]
  push_cast
  simp only [zero_add]
  change (1+(3:ZMod 3)*(a+b-c-d))*(9*c+(4+9*d)) - 3*b*(4+9*d) = 1
  rw [show (3:ZMod 3)=0 from by decide,show (9:ZMod 3)=0 from by decide,
    show (4:ZMod 3)=1 from by decide]
  ring

theorem upperDifference_ne_one {M : ℕ} (mp : 0<M) (three : 3 ∣ M) : upperDifference three ≠ 1 := by
  intro eqn
  obtain ⟨k,hk⟩ := upperDifference_detected mp three
  rw [eqn] at hk
  change (exponentRoot.symm 1).toAdd=1 at hk
  rw [map_one,toAdd_one] at hk
  exact zero_ne_one hk

end OggCES.J0.CubicDescent
