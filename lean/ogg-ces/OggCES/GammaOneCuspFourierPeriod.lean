import OggCES.GammaOneCuspFourierOrder
import OggCES.PrimePowerTowerGalois
import OggCES.EvenTowerRational

/-! # The pole multiplicity divides every parabolic period of a Fourier cusp -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup ModularGroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.GoodHecke
open scoped MatrixGroups

abbrev projectiveGammaOne (N : ℕ) : Subgroup SL(2,ℤ) := Gamma1 N ⊔ Subgroup.zpowers (-1)

private def signedGroup (H : Subgroup SL(2,ℤ)) : Subgroup SL(2,ℤ) where
  carrier := {g | g ∈ H ∨ -g ∈ H}
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    rintro a b (ha|ha) (hb|hb)
    · exact Or.inl (H.mul_mem ha hb)
    · exact Or.inr (by simpa using H.mul_mem ha hb)
    · exact Or.inr (by simpa using H.mul_mem ha hb)
    · exact Or.inl (by simpa using H.mul_mem ha hb)
  inv_mem' := by
    rintro a (ha|ha)
    · exact Or.inl (H.inv_mem ha)
    · exact Or.inr (by simpa using H.inv_mem ha)

theorem mem_sup_negative (H : Subgroup SL(2,ℤ)) (g : SL(2,ℤ)) :
    g ∈ H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ)) ↔ g ∈ H ∨ -g ∈ H := by
  have left : H ≤ signedGroup H := fun _ h ↦ Or.inl h
  have right : Subgroup.zpowers (-1 : SL(2,ℤ)) ≤ signedGroup H :=
    Subgroup.zpowers_le.mpr (Or.inr (by simp))
  have e : H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ)) ≤ signedGroup H := sup_le left right
  refine ⟨fun h ↦ e h,?_⟩
  rintro (h|h)
  · exact (show H ≤ H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ)) from le_sup_left) h
  · let K := H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))
    have rightK : Subgroup.zpowers (-1 : SL(2,ℤ)) ≤ K := le_sup_right
    have leftK : H ≤ K := le_sup_left
    simpa using K.mul_mem (rightK (Subgroup.mem_zpowers _)) (leftK h)

variable (N : ℕ) [NeZero N]
local notation "F" => x1FunctionFieldBar N

private theorem slash_signed (g : SL(2,ℤ)) (hg : g ∈ projectiveGammaOne N) (f : F) :
    modularSlash g (geometricEmbedding N f).val = (geometricEmbedding N f).val := by
  rcases (mem_sup_negative _ _).mp hg with a|a
  · exact (geometricEmbedding N f).property g a
  · have same := (geometricEmbedding N f).property (-g) a
    rwa [← neg_one_mul g,modularSlash_mul,modularSlash_negative_identity] at same

/-- At a cusp fixed by the indicated parabolic, multiplication of an exponent in
the support by the signed period gives an integer. -/
theorem cuspExpansion_integral_period (g : SL(2,ℤ)) (t : ℤ)
    (period : g*T^t*g⁻¹ ∈ projectiveGammaOne N) (f : F) {a : ℚ}
    (coeff : (cuspExpansion N g f).coeff a ≠ 0) : ∃ k : ℤ, (t:ℚ)*a = k := by
  let x := (geometricEmbedding N f).val
  let y := modularSlash g x
  have fixed : modularSlash (T^t) y = y := by
    change modularSlash (T^t) (modularSlash g x) = modularSlash g x
    rw [← modularSlash_mul,show g*T^t=(g*T^t*g⁻¹)*g by group,modularSlash_mul,slash_signed N _ period f]
  have con := congrArg (fun z : tower ↦ z.val.coeff a) fixed
  rw [DyadicCharacter.slashT_coeff] at con
  have phase := mul_right_cancel₀ coeff (con.trans (one_mul _).symm)
  have expEq : Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I*(a:ℂ))) = 1 := by
    rw [Complex.exp_int_mul]
    simpa [Units.val_zpow_eq_zpow_val,translationCharacter] using phase
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp expEq
  have nz : (2*Real.pi*Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have val : (t:ℂ)*(a:ℂ) = k := by
    apply mul_right_cancel₀ nz
    linear_combination hk
  exact ⟨k,by exact_mod_cast val⟩

/-- The normalized pole order of j at g∞ divides the length of any parabolic
period. A uniformizer detects the denominator of the leading exponent. -/
theorem cusp_pole_dvd_period (g : SL(2,ℤ)) (t : ℤ) (period : g*T^t*g⁻¹ ∈ projectiveGammaOne N) :
    -(fourierCuspPlace N g).ord (geometricJ N) ∣ t := by
  let v := fourierCuspPlace N g
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have one := v.ord_coe_irreducible hπ
  have nz : (π : F) ≠ 0 := fun h ↦ (by decide : (0:ℤ) ≠ 1) (by simpa only [h,v.ord_zero] using one)
  let x := cuspExpansion N g (π : F)
  have lead : x.coeff x.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr nz)
  obtain ⟨k,hk⟩ := cuspExpansion_integral_period N g t period (π:F) lead
  have w := fourierCuspPlace_order N g (π:F) nz
  change ((v.ord (π:F):ℤ):ℚ) = -((v.ord (geometricJ N):ℤ):ℚ)*x.order at w
  rw [one,Int.cast_one] at w
  refine ⟨k,?_⟩
  have e : (t:ℚ) = -((v.ord (geometricJ N):ℤ):ℚ)*(k:ℚ) := by
    rw [← hk]
    linear_combination (t:ℚ)*w
  exact_mod_cast e

end OggCES.J1.Cuspidal

