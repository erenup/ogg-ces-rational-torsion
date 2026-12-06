import Theorems.Thm_ModularCurve_deg_eq_one_modularFunctionFieldBar

/-! # A finite presentation of a geometric modular divisor by its support -/

noncomputable section
open AlgebraicCurve ModularCurve

namespace OggCES.DyadicPicard

/-- The finite indexing of the support used for the tensor product of point ideals. -/
def supportEnumeration {α : Type*} (d : α →₀ ℤ) :
    Fin (Fintype.card d.support) ≃ d.support := (Fintype.equivFin _).symm

abbrev placeAt {α : Type*} (d : α →₀ ℤ) (i : Fin (Fintype.card d.support)) : α :=
  (supportEnumeration d i).val

/-- Positive and negative multiplicities of the same support enumeration
reconstruct the specified divisor, including the empty divisor. -/
theorem signed_support_sum {α : Type*} (d : α →₀ ℤ) :
    d = ∑ i, Finsupp.single (placeAt d i)
      (((d (placeAt d i)).toNat : ℤ) - (-(d (placeAt d i))).toNat) := by
  classical
  simp only [Int.toNat_sub_toNat_neg]
  symm
  calc
    _ = ∑ x : d.support, Finsupp.single x.val (d x.val) :=
      (supportEnumeration d).sum_comp (fun x ↦ Finsupp.single x.val (d x.val))
    _ = ∑ x ∈ d.support, Finsupp.single x (d x) := by
      rw [Finset.univ_eq_attach d.support]
      exact Finset.sum_attach d.support (fun x ↦ Finsupp.single x (d x))
    _ = d := Finsupp.sum_single d

/-- On the geometric modular curve every place has degree one. Thus the
signed multiplicities of any degree-zero divisor sum to zero. -/
theorem signed_support_degree_zero (N : ℕ) [NeZero N]
    (D : Divisor.degZero (K := AlgebraicClosure ℚ) (F := ↥(modularFunctionFieldBar N))) :
    let d := D.val
    ∑ i, (((d (placeAt d i)).toNat : ℤ) - (-(d (placeAt d i))).toNat) = 0 := by
  let d := D.val
  have hd := congrArg Divisor.degree (signed_support_sum d)
  simp only [map_sum, Divisor.degree_single, deg_eq_one_modularFunctionFieldBar, Nat.cast_one, mul_one] at hd
  exact hd.symm.trans D.property

end OggCES.DyadicPicard

