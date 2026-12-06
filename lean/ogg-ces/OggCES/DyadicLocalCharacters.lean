import OggCES.DyadicPrimePowerInvolutions

/-! # No dyadic character at an odd local special linear factor -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups

variable {p e : ℕ} [Fact p.Prime] {A : Type*} [Group A]

/-- The reduction kernel has odd cardinality at all positive exponents. -/
theorem slResidue_odd_kernel (he : 0<e) (odd : Odd p) :
    Odd (Nat.card (slResidue (p:=p) he).ker) := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  apply Nat.not_even_iff_odd.mp
  intro even
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=(slResidue (p:=p) he).ker) 2
    (even_iff_two_dvd.mp even)
  have sq := pow_orderOf_eq_one x
  rw [hx] at sq
  have sx : x.val^2=1 := congrArg Subtype.val sq
  rcases (sl_square_eq_one_iff he odd x.val).mp sx with one | neg
  · have h : x=1 := Subtype.ext one
    simp [h] at hx
  · exact slResidue_neg_one he odd (neg ▸ x.property)

theorem slResidue_surjective (he : 0<e) : Function.Surjective (slResidue (p:=p) he) := by
  intro g
  apply SL2.transvection_induction (P:=fun g ↦ g∈(slResidue (p:=p) he).range) _ _ g
  · intro i j ne c
    refine ⟨SpecialLinearGroup.transvection ne (c.val : ZMod (p^e)),?_⟩
    ext k l
    change residueHom he ((1 + Matrix.single i j (c.val : ZMod (p^e))) k l) =
      (1 + Matrix.single i j c) k l
    classical
    simp only [Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,map_add]
    split_ifs <;> simp
  · exact fun _ _ ↦ Subgroup.mul_mem _

private theorem transvection_order {i j : Fin 2} (ij : i≠j) (c : ZMod p) :
    (SpecialLinearGroup.transvection ij c)^p=1 := by
  have pow (n : ℕ) : (SpecialLinearGroup.transvection ij c)^n =
      SpecialLinearGroup.transvection ij (n • c) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,add_smul,one_smul,SpecialLinearGroup.transvection_add]
  rw [pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,SpecialLinearGroup.transvection_coeff_zero]

/-- The local factor contributes no character with values of two-power order,
also for r=3 and e>1. -/
theorem sl_no_two_character (he : 0<e) (odd : Odd p) (two : IsPGroup 2 A)
    (χ : SL(2,ZMod (p^e)) →* A) : χ=1 := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have kill {x : A} {d : ℕ} (od : Odd d) (h : x^d=1) : x=1 :=
    (two.powEquiv od.coprime_two_left).injective (by simpa only [IsPGroup.powEquiv_apply,one_pow] using h)
  let f := slResidue (p:=p) he
  have kernel : f.ker ≤ χ.ker := by
    intro x hx
    let a : f.ker := ⟨x,hx⟩
    have h := congrArg (χ.comp f.ker.subtype) (pow_card_eq_one' (x:=a))
    simp only [map_pow,map_one] at h
    exact kill (slResidue_odd_kernel he odd) h
  let onto := slResidue_surjective (p:=p) he
  let δ := f.liftOfRightInverse _ (Function.surjInv_eq onto) ⟨χ,kernel⟩
  have agree : δ.comp f=χ := f.liftOfRightInverse_comp _ (Function.surjInv_eq onto) ⟨χ,kernel⟩
  have trivial (g : SL(2,ZMod p)) : δ g=1 := by
    induction g using SL2.transvection_induction with
    | htransvec i j ij c =>
      exact kill odd (by rw [← map_pow,transvection_order,map_one])
    | hmul x y hx hy => rw [map_mul,hx,hy,one_mul]
  ext x
  rw [← agree]
  exact trivial _

end OggCES.J0.DyadicCohomology

