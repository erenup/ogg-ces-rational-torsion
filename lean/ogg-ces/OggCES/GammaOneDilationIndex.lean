import OggCES.GammaOneDilationGroup
import Mathlib.GroupTheory.Index

/-! # The relative index of the dilated Γ₁ subgroup -/

noncomputable section
namespace OggCES.J1.Dilation
open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

private theorem reduced_entries {p M : ℕ} (level : p ∣ M) (g : Gamma1 M) :
    (g.val 0 0 : ZMod p) = 1 ∧ (g.val 1 1 : ZMod p) = 1 ∧ (g.val 1 0 : ZMod p) = 0 := by
  have pp : (p:ℤ) ∣ (M:ℤ) := by exact_mod_cast level
  obtain ⟨a,d,c⟩ := gammaOne_entries.mp g.property
  exact (Gamma1_mem p _).mp (gammaOne_entries.mpr ⟨pp.trans a,pp.trans d,pp.trans c⟩)

/-- The upper-right entry is additive modulo every divisor of the level. -/
def translationResidue {p M : ℕ} (level : p ∣ M) : Gamma1 M →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (g.val 0 1 : ZMod p)
  map_one' := by change ((0:ℤ) : ZMod p) = 0; simp
  map_mul' g h := by
    change (((g.val.val*h.val.val) 0 1 : ℤ) : ZMod p) = (g.val 0 1 : ZMod p) + h.val 0 1
    rw [(two_mul_expl _ _).2.1,Int.cast_add,Int.cast_mul,Int.cast_mul,
      (reduced_entries level g).1,(reduced_entries level h).2.1,one_mul,mul_one]
    exact add_comm _ _

private theorem translation_ker {p M : ℕ} (level : p ∣ M) (g : Gamma1 M) :
    g ∈ (translationResidue level).ker ↔ (p:ℤ) ∣ g.val 0 1 :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private theorem translation_onto {p M : ℕ} (level : p ∣ M) :
    Function.Surjective (translationResidue level) := by
  intro u
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective (Multiplicative.toAdd u)
  have mem : (T^t) ∈ Gamma1 M := by
    rw [Gamma1_mem]
    simp [coe_T_zpow]
  refine ⟨⟨T^t,mem⟩,?_⟩
  change ((((T^t : SL(2,ℤ)).val 0 1 : ℤ)) : ZMod p) = Multiplicative.toAdd u
  rw [coe_T_zpow]
  exact ht

private def diagonalQuotient (M : ℕ) (g : SL(2,ℤ)) : ℤ := (g 0 0 - 1) / (M:ℤ)

private theorem diagonal_entry {M : ℕ} (g : Gamma1 M) :
    g.val 0 0 = 1+(M:ℤ)*diagonalQuotient M g.val := by
  have e := Int.mul_ediv_cancel' (gammaOne_entries.mp g.property).1
  unfold diagonalQuotient
  omega

/-- On the kernel of the upper-right residue, the first diagonal entry gives
a second additive residue by dividing its difference from 1 by the level. -/
def diagonalResidue {p M : ℕ} (hm : 0 < M) (level : p ∣ M) :
    (translationResidue level).ker →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (diagonalQuotient M g.val.val : ZMod p)
  map_one' := by
    change ((((1:ℤ)-1)/(M:ℤ) : ℤ) : ZMod p) = 0
    simp
  map_mul' g h := by
    let a := diagonalQuotient M g.val.val
    let d := diagonalQuotient M h.val.val
    obtain ⟨b,hb⟩ := (translation_ker level g.val).mp g.property
    obtain ⟨c,hc⟩ := (gammaOne_entries.mp h.val.property).2.2
    have pp : (p:ℤ) ∣ (M:ℤ) := by exact_mod_cast level
    obtain ⟨t,ht⟩ := pp
    have entry : (g.val.val*h.val.val) 0 0 - 1 =
        (M:ℤ)*(a+d+(p:ℤ)*(t*a*d+b*c)) := by
      change (g.val.val.val*h.val.val.val) 0 0 - 1 = _
      rw [(two_mul_expl _ _).1,diagonal_entry g.val,diagonal_entry h.val,hb,hc]
      dsimp only [a,d]
      rw [ht]
      ring
    change ((((g.val.val*h.val.val) 0 0-1)/(M:ℤ) : ℤ) : ZMod p) = (a:ZMod p)+d
    rw [entry,Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]
    simp

private def diagonalMatrix (M : ℕ) (a : ℤ) : SL(2,ℤ) :=
  ⟨!![1+(M:ℤ)*a,-((M:ℤ)*a);(M:ℤ)*a,1-(M:ℤ)*a],by rw [det_fin_two_of]; ring⟩

private theorem diagonal_onto {p M : ℕ} (hm : 0 < M) (level : p ∣ M) :
    Function.Surjective (diagonalResidue hm level) := by
  intro u
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (Multiplicative.toAdd u)
  have mem : diagonalMatrix M a ∈ Gamma1 M := by
    apply gammaOne_entries.mpr
    change (M:ℤ) ∣ 1+(M:ℤ)*a-1 ∧ (M:ℤ) ∣ 1-(M:ℤ)*a-1 ∧ (M:ℤ) ∣ (M:ℤ)*a
    simp
  let g : Gamma1 M := ⟨diagonalMatrix M a,mem⟩
  have ker : g ∈ (translationResidue level).ker := by
    apply (translation_ker level g).mpr
    change (p:ℤ) ∣ -((M:ℤ)*a)
    exact dvd_neg.mpr ((show (p:ℤ) ∣ (M:ℤ) by exact_mod_cast level).trans (dvd_mul_right _ _))
  refine ⟨⟨g,ker⟩,?_⟩
  change (((1+(M:ℤ)*a-1)/(M:ℤ) : ℤ) : ZMod p) = Multiplicative.toAdd u
  simpa [Int.mul_ediv_cancel_left _ (show (M:ℤ) ≠ 0 by exact_mod_cast hm.ne')] using ha

private theorem ker_diagonal_iff {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    (g : (translationResidue level).ker) :
    g ∈ (diagonalResidue hm level).ker ↔ g.val.val ∈ shiftedGammaOne p M := by
  change (diagonalQuotient M g.val.val : ZMod p) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, shifted_entries hp]
  have gd := (gammaOne_entries.mp g.val.property).2.2
  have gb := (translation_ker level g.val).mp g.property
  have e := diagonal_entry g.val
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := gb
    obtain ⟨c,hc⟩ := gd
    have detg := (Matrix.det_fin_two g.val.val.val).symm.trans g.val.val.property
    rw [e,ha,hb,hc] at detg
    refine ⟨⟨a,?_⟩,⟨b*c-a*g.val.val 1 1,?_⟩,⟨c,hc⟩,⟨b,hb⟩⟩
    · rw [e,ha]
      ring
    · linear_combination detg
  · rintro ⟨⟨a,ha⟩,_,_,_⟩
    refine ⟨a,?_⟩
    unfold diagonalQuotient
    rw [ha,mul_assoc,mul_left_comm,Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]

private theorem residue_index {G : Type*} [Group G] {p : ℕ}
    (q : G →* Multiplicative (ZMod p)) (onto : Function.Surjective q) : q.ker.index = p := by
  rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective q onto,Nat.card_congr Subgroup.topEquiv.toEquiv]
  exact Nat.card_zmod p

/-- The subgroup δΓ₁(pM)δ⁻¹ has index p² in Γ₁(M) whenever p divides M. -/
theorem shifted_relIndex {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M) :
    (shiftedGammaOne p M).relIndex (Gamma1 M) = p^2 := by
  let A := (shiftedGammaOne p M).subgroupOf (Gamma1 M)
  let B := (translationResidue level).ker
  have incl : A ≤ B := by
    intro g hg
    exact (translation_ker level g).mpr ((shifted_entries hp g.val).mp hg).2.2.2
  have ker : A.subgroupOf B = (diagonalResidue hm level).ker := by
    ext g
    exact (ker_diagonal_iff hp hm level g).symm
  change A.index = p^2
  rw [← Subgroup.relIndex_mul_index incl,Subgroup.relIndex,ker,
    residue_index _ (diagonal_onto hm level),show B.index = p from residue_index _ (translation_onto level),pow_two]

end OggCES.J1.Dilation

