import OggCES.CubicCongruenceElimination
import OggCES.DyadicPrimePowerInvolutions

/-! # The finite groups Q and Q' of Lemma C

The second factor is the actual image of Γ₀(M) modulo m₀.
Q' is the image of the lower Borel condition inside the projective
quotient Q, so restriction uses its subgroup inclusion. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

abbrev levelImage (M m : ℕ) := (reduceOn M m).range

def imageSign (M m : ℕ) : levelImage M m := (reduceOn M m).rangeRestrict (negativeId M)

theorem imageSign_value (M m : ℕ) : (imageSign M m).val= -1 := by
  ext i j
  change ((((-1 : SL(2,ℤ)) i j):ℤ) : ZMod m)=(-1 : SL(2,ZMod m)) i j
  fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_neg]

abbrev productGroup (r e M m : ℕ) := SL(2,ZMod (r^e)) × levelImage M m

def diagonalSign (r e M m : ℕ) : productGroup r e M m := (-1,imageSign M m)

theorem diagonalSign_square (r e M m : ℕ) : (diagonalSign r e M m)^2=1 := by
  apply Prod.ext
  · exact neg_one_sq
  · apply Subtype.ext
    change (imageSign M m).val^2=1
    rw [imageSign_value,neg_one_sq]

theorem diagonalSign_central (r e M m : ℕ) (x : productGroup r e M m) :
    Commute (diagonalSign r e M m) x := by
  apply Prod.ext
  · change (-1)*x.1=x.1*(-1)
    simp
  · apply Subtype.ext
    change (imageSign M m).val*x.2.val=x.2.val*(imageSign M m).val
    simp [imageSign_value]

def diagonalSigns (r e M m : ℕ) : Subgroup (productGroup r e M m) where
  carrier := {x | x=1 ∨ x=diagonalSign r e M m}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (by simpa only [pow_two] using diagonalSign_square r e M m)
  inv_mem' := by
    rintro _ (rfl|rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using diagonalSign_square r e M m))

instance (r e M m : ℕ) : (diagonalSigns r e M m).Normal where
  conj_mem := by
    rintro _ (rfl|rfl) g
    · exact Or.inl (by simp)
    · exact Or.inr (by rw [← (diagonalSign_central r e M m g).eq,mul_inv_cancel_right])

abbrev projectiveProduct (r e M m : ℕ) := productGroup r e M m ⧸ diagonalSigns r e M m

abbrev projectivize (r e M m : ℕ) : productGroup r e M m →* projectiveProduct r e M m :=
  QuotientGroup.mk' (diagonalSigns r e M m)

def lowerBorel (r : ℕ) : Subgroup SL(2,ZMod r) where
  carrier := {g | g 0 1=0}
  one_mem' := rfl
  mul_mem' := by
    intro g h (hg : g 0 1=0) (hh : h 0 1=0)
    change (g.val*h.val) 0 1=0
    simp [Matrix.mul_apply,Fin.sum_univ_two,hg,hh]
  inv_mem' := by
    intro g (hg : g 0 1=0)
    change (g⁻¹).val 0 1=0
    rw [SpecialLinearGroup.SL2_inv_expl]
    simpa using hg

def borelProduct {r e : ℕ} [Fact r.Prime] (he : 0<e) (M m : ℕ) :
    Subgroup (projectiveProduct r e M m) :=
  (((lowerBorel r).comap (slResidue he)).prod (⊤ : Subgroup (levelImage M m))).map (projectivize r e M m)

def imageInBorel {r e : ℕ} [Fact r.Prime] (he : 0<e) (M m : ℕ) :
    levelImage M m →* borelProduct (r:=r) he M m :=
  ((projectivize r e M m).comp (MonoidHom.inr _ _)).codRestrict _ fun h ↦
    ⟨(1,h),⟨Subgroup.one_mem _,Subgroup.mem_top _⟩,rfl⟩

end OggCES.J0.DyadicCohomology

