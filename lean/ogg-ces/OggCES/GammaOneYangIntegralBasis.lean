import OggCES.GammaOneYangCRTExponents

/-! # The integral exponent basis for the full cusp divisor matrix -/

noncomputable section
namespace OggCES.J1.Yang

variable {N : ℕ}
local notation "I" => {j : ℕ // j ∈ indices N}

private def rowCombination (cop : N.Coprime 12) (v : I → ℤ) (j : ℕ) : ℤ :=
  ∑ i : I, v i * appendixRow cop i.val j

private theorem row_away (cop : N.Coprime 12) (i j : ℕ) (ne : j ≠ 1) :
    appendixRow cop i j = if j=i then 1 else 0 := by
  by_cases h : i=1 <;> simp [appendixRow,h,ne]

private theorem combination_at (cop : N.Coprime 12) (v : I → ℤ) (i : I) (ne : i.val ≠ 1) :
    rowCombination cop v i.val = v i := by
  rw [rowCombination,Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun k _ diff ↦ ?_)]
  · rw [row_away _ _ _ ne,if_pos rfl,mul_one]
  · rw [row_away _ _ _ ne,if_neg (fun h ↦ diff (Subtype.ext h.symm)),mul_zero]

private theorem combination_outside (cop : N.Coprime 12) (one : 1 ∈ indices N) (v : I → ℤ) (j : ℕ) (miss : j ∉ indices N) :
    rowCombination cop v j = 0 := by
  have ne : j ≠ 1 := fun e ↦ miss (e ▸ one)
  apply Finset.sum_eq_zero
  intro i _
  have diff : j ≠ i.val := fun h ↦ miss (by simpa only [h] using i.property)
  rw [row_away _ _ _ ne,if_neg diff,mul_zero]

private theorem moment_combination (cop : N.Coprime 12) (one : 1 ∈ indices N) (v : I → ℤ) :
    moment N (fun j ↦ (basisCorrection cop j:ℤ)) (rowCombination cop v) = v ⟨1,one⟩ * (12*(N:ℤ)) := by
  let w (j : ℕ) : ℤ := basisCorrection cop j
  have distrib : moment N w (rowCombination cop v) = ∑ i : I, v i * moment N w (appendixRow cop i.val) := by
    simp only [moment,rowCombination,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
  rw [distrib,Finset.sum_eq_single_of_mem (⟨1,one⟩ : I) (Finset.mem_univ _) (fun i _ ne ↦ ?_)]
  · rw [show moment N w (appendixRow cop 1) = _ from correction_moment_row cop one one,if_pos rfl]
  · rw [show moment N w (appendixRow cop i.val) = _ from correction_moment_row cop one i.property,
      if_neg (fun z ↦ ne (Subtype.ext z)),mul_zero]

/-- Linear combinations of the manuscript's rows, as integral admissible exponents. -/
def appendixBasisMap (cop : N.Coprime 12) (one : 1 ∈ indices N) : (I → ℤ) →+ exponentLattice N where
  toFun v := ⟨rowCombination cop v,⟨(yangLattice_iff_correction cop _).mpr
    ((moment_combination cop one v).symm ▸ dvd_mul_left _ _),combination_outside cop one v⟩⟩
  map_zero' := by apply Subtype.ext; funext j; simp [rowCombination]
  map_add' v u := by apply Subtype.ext; funext j; simp [rowCombination,add_mul,Finset.sum_add_distrib]

/-- A coordinate vector maps to the corresponding integral row. -/
theorem appendixBasisMap_single (cop : N.Coprime 12) (one : 1 ∈ indices N) (i : I) :
    (appendixBasisMap cop one (Pi.single i 1)).val = appendixRow cop i.val := by
  funext j
  change (∑ k : I, (Pi.single i (1:ℤ) : I → ℤ) k * appendixRow cop k.val j) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun k _ ne ↦ by rw [Pi.single_eq_of_ne ne,zero_mul]),
    Pi.single_eq_same,one_mul]

private theorem eq_of_away_and_moment (cop : N.Coprime 12) (one : 1 ∈ indices N) {a b : ℕ → ℤ}
    (away : ∀ j, j ≠ 1 → a j = b j)
    (equal : moment N (fun j ↦ (basisCorrection cop j:ℤ)) a = moment N (fun j ↦ (basisCorrection cop j:ℤ)) b) : a=b := by
  funext j
  by_cases e : j=1
  · subst j
    have h := sub_eq_zero.mpr equal
    unfold moment at h
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 1 one (fun k _ ne ↦ by rw [away _ ne,sub_self])] at h
    have w1 : ((basisCorrection cop 1:ℕ):ℤ) = 1 := by simp [basisCorrection]
    simpa only [w1,one_mul,sub_eq_zero] using h
  · exact away j e

/-- The rows 12N e₁ and eᵢ−cᵢ e₁ form an integral basis of the exponent lattice. -/
theorem appendixBasisMap_bijective (cop : N.Coprime 12) (pos : 0 < N) (one : 1 ∈ indices N) :
    Function.Bijective (appendixBasisMap cop one) := by
  let w (j : ℕ) : ℤ := basisCorrection cop j
  constructor
  · intro a b eqn
    have f : rowCombination cop a = rowCombination cop b := congrArg Subtype.val eqn
    have z := congrArg (moment N w) f
    change moment N (fun j ↦ (basisCorrection cop j:ℤ)) _ = moment N _ _ at z
    rw [moment_combination cop one,moment_combination cop one] at z
    have first := mul_right_cancel₀ (mul_ne_zero (by decide : (12:ℤ)≠0) (Int.natCast_ne_zero.mpr pos.ne')) z
    funext i
    by_cases h : i.val=1
    · have e : i = ⟨1,one⟩ := Subtype.ext h
      rwa [e]
    · exact (combination_at cop a i h).symm.trans ((congrFun f i.val).trans (combination_at cop b i h))
  · intro m
    let a (i : I) := if i.val=1 then moment N w m.val/(12*(N:ℤ)) else m.val i.val
    refine ⟨a,Subtype.ext (eq_of_away_and_moment cop one ?_ ?_)⟩
    · intro j ne
      change rowCombination cop a j = m.val j
      by_cases hj : j ∈ indices N
      · exact (combination_at cop a ⟨j,hj⟩ ne).trans (if_neg ne)
      · rw [combination_outside cop one a j hj,m.property.2 j hj]
    · change moment N (fun j ↦ (basisCorrection cop j:ℤ)) (rowCombination cop a) = _
      rw [moment_combination cop one]
      change (if (1:ℕ)=1 then moment N w m.val/(12*(N:ℤ)) else m.val 1)*(12*(N:ℤ)) = _
      rw [if_pos rfl,Int.ediv_mul_cancel ((yangLattice_iff_correction cop _).mp m.property.1)]

end OggCES.J1.Yang

