import OggCES.GammaOneYangAllDiamonds
import OggCES.PatternOperators

/-! # Integral Euler products for the good Hecke translates of Yang units -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve OggCES.J0 OggCES.J1.Cuspidal PowerSeries
variable {N r : ℕ} [NeZero N]

private def signedCount (x a : ZMod N) : ℤ :=
  (if x = a then 1 else 0) + (if x = -a then 1 else 0)

omit [NeZero N] in
private theorem signedCount_neg (x a : ZMod N) : signedCount x (-a) = signedCount x a := by
  simp only [signedCount,neg_neg,add_comm]

omit [NeZero N] in
private theorem signedCount_mul_unit (x a : ZMod N) (d : (ZMod N)ˣ) :
    signedCount (x*d.val) a = signedCount x (a*d⁻¹.val) := by
  have test (y : ZMod N) : x*d.val = y ↔ x = y*d⁻¹.val := by
    constructor
    · rintro rfl
      simp [mul_assoc]
    · intro eqn
      rw [eqn,mul_assoc]
      simp
  simp only [signedCount,test,neg_mul]

omit [NeZero N] in
private theorem basis_exponents (a : ↥(indices N)) (i : ℕ) :
    exponents N (singlePower N a.val) i = (12*(N:ℤ))*signedCount (N:=N) ((i+1:ℕ):ZMod N) (a.val:ZMod N) := by
  classical
  unfold exponents
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem a.val a.property (fun j _ h ↦ by
    rw [singlePower,if_neg h,zero_smul,Pi.zero_apply])]
  simp only [singlePower,Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
  rfl

/-- Each powered Yang factor has the full integral diamond recurrence on its Euler
exponents, in particular for characteristics divisible by primes of the level. -/
theorem exists_basis_hecke_translate (odd : Odd N) (a : ↥(indices N)) (good : r.Coprime N) (pos : 0<r) :
    ∃ b : ↥(indices N), Diamond.pullback N (ZMod.unitOfCoprime r good) (basisUnit odd a).val =
      (basisUnit odd b).val ∧
      ∀ i : ℕ, exponents N (singlePower N a.val) ((i+1)*r-1) = exponents N (singlePower N b.val) i := by
  let d := ZMod.unitOfCoprime r good
  let y : ZMod N := (a.val : ZMod N)*d⁻¹.val
  have bounds := Finset.mem_Icc.mp (show a.val ∈ Finset.Icc 1 ((N-1)/2) from a.property)
  have na : (a.val:ZMod N) ≠ 0 := fun z ↦
    (Nat.not_dvd_of_pos_of_lt (by omega : 0<a.val) (by omega : a.val<N)) ((ZMod.natCast_eq_zero_iff ..).mp z)
  have ny : y ≠ 0 := by
    intro zero
    apply na
    calc
      (a.val : ZMod N) = y*d.val := by simp [y,mul_assoc]
      _ = 0 := by rw [zero,zero_mul]
  have off : ¬ N ∣ y.val := fun h ↦ ny ((ZMod.natCast_zmod_val y).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr h))
  obtain ⟨valid,rep⟩ := representative_spec odd off
  let b : ↥(indices N) := ⟨_,valid⟩
  have signed : y = (b.val : ZMod N) ∨ y = -(b.val : ZMod N) := by
    simpa only [ZMod.natCast_zmod_val] using rep
  refine ⟨b,?_,?_⟩
  · simpa only [inv_inv] using pullback_basis_of_signed_residue odd a b d⁻¹ signed
  · intro i
    have shift := Nat.sub_add_cancel (m:=1) (Nat.mul_pos (Nat.succ_pos i) pos)
    rw [basis_exponents,basis_exponents,shift,Nat.cast_mul]
    change (12*(N:ℤ))*signedCount (((i+1:ℕ):ZMod N)*d.val) a.val = _
    rw [signedCount_mul_unit]
    change (12*(N:ℤ))*signedCount _ y = _
    rcases signed with h|h
    · rw [h]
    · rw [h,signedCount_neg]

/-- For an integral Euler sequence and its translated sequence, the divided norm
and the dilated translate multiply to the original product times the r-th power
of the translate. The equality is over the integers before any reduction. -/
theorem hecke_product_of_exponents (r : ℕ) (hr : 0<r) (e b : ℕ → ℤ)
    (eqn : ∀ i, e ((i+1)*r-1) = b i) :
    expand r hr.ne' (EulerRoot.product b) * EulerRoot.dividedNorm r (EulerRoot.product e) =
      EulerRoot.product e * (EulerRoot.product b)^r := by
  rw [EulerRoot.expand_product,EulerRoot.dividedNorm,EulerRoot.exponents_product,
    ← EulerRoot.product_nsmul,← EulerRoot.product_add,← EulerRoot.product_add]
  apply congrArg EulerRoot.product
  funext i
  rw [eqn]
  by_cases divides : r ∣ i+1
  · have pos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) divides) hr
    have h := (eqn ((i+1)/r-1)).symm
    rw [Nat.sub_add_cancel (m:=1) pos,Nat.div_mul_cancel divides,Nat.add_sub_cancel] at h
    simp only [EulerRoot.expandExponents,divides,if_true,h,add_zero]
  · simp [EulerRoot.expandExponents,divides,add_comm]

end OggCES.J1.Yang

