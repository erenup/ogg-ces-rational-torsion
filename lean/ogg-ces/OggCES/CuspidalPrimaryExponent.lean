import OggCES.PrimaryAssembly

/-! # Removing prime-to-p factors from an annihilator of a torsion quotient -/

namespace OggCES

/-- Suppose that H consists of torsion points, that mcH is contained in A,
and that away from p every primary component of H already lies in A. If
c is prime to p then mH is contained in A, without any finiteness assumption. -/
theorem nsmul_mem_of_primary_containment {G : Type*} [AddCommGroup G] (H A : AddSubgroup G)
    {p m c : ℕ} (cop : p.Coprime c) (torsion : H ≤ AddCommGroup.torsion G)
    (ann : ∀ x ∈ H, (m*c) • x ∈ A)
    (away : ∀ r : ℕ, r.Prime → r ≠ p → H ⊓ AddCommGroup.primaryComponent G r ≤ A)
    {x : G} (hx : x ∈ H) : m • x ∈ A := by
  let f : H →+ G := m • H.subtype
  let q := QuotientAddGroup.mk' A
  let y : H := ⟨x, hx⟩
  have tor : y ∈ AddCommGroup.torsion H := by
    obtain ⟨n, pos, eqn⟩ := ((AddCommGroup.mem_torsion x).mp (torsion hx)).exists_nsmul_eq_zero
    exact (AddCommGroup.mem_torsion y).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, pos, Subtype.ext eqn⟩)
  have all : AddCommGroup.torsion H ≤ A.comap f := by
    apply torsion_le_of_primary_le
    intro r prime z hz
    obtain ⟨k, eqn⟩ := hz
    have kill : r^k • z.val = 0 := congrArg H.subtype eqn
    change m • z.val ∈ A
    by_cases same : r = p
    · subst r
      apply (QuotientAddGroup.eq_zero_iff (N := A) _).mp
      apply (nsmul_eq_zero_iff_of_coprime (cop.pow_left k)).mp
      change p^k • q (m • z.val) = 0 ∧ c • q (m • z.val) = 0
      constructor
      · rw [← map_nsmul, smul_comm, kill, nsmul_zero, map_zero]
      · rw [← map_nsmul, ← mul_smul, Nat.mul_comm]
        exact (QuotientAddGroup.eq_zero_iff (N := A) _).mpr (ann z.val z.property)
    · exact A.nsmul_mem (away r prime same ⟨z.property, ⟨k, kill⟩⟩) m
  exact all tor

end OggCES
