import OggCES.IntegerCokernelCertificate

/-! # Rowwise kernel verification for the larger integer certificates -/

namespace OggCES.IntegerCokernel

/-- The equality test for a single row of two integer matrices. -/
def rowEq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) : Bool :=
  (List.finRange n).all fun j ↦ decide (A i j = B i j)

/-- Independently checked rows give the matrix equality. -/
theorem eq_of_row_checks {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : ∀ i, rowEq A B i = true) : A=B := by
  funext i j
  exact of_decide_eq_true (List.all_eq_true.mp (h i) j (by simp))

end OggCES.IntegerCokernel

