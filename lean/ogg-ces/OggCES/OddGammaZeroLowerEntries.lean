import OggCES.GammaZeroThreeGenerators

/-! # An odd lower-entry test on Γ₀(N) at odd level -/

namespace OggCES.J0.CubicCharacter
open Matrix CongruenceSubgroup
open scoped MatrixGroups

/-- At odd level the matrices with odd lower-left entry generate Γ₀(N).
For any even lower entry, one multiplication by the standard lower
unipotent suffices. This formulation also tests transformation laws. -/
theorem odd_lower_entry_test {N : ℕ} (odd : Odd N) (P : Gamma0 N → Prop)
    (cancel : ∀ g h, P g → P (g*h) → P h)
    (test : ∀ g : Gamma0 N, Odd (g.val 1 0) → P g) (g : Gamma0 N) : P g := by
  by_cases og : Odd (g.val 1 0)
  · exact test g og
  have ec := Int.not_odd_iff_even.mp og
  have oa : Odd (g.val 0 0) := by
    by_contra no
    have ev := ((Int.not_odd_iff_even.mp no).mul_right (g.val 1 1)).sub (ec.mul_left (g.val 0 1))
    have det := (det_fin_two g.val.val).symm.trans g.val.property
    rw [det] at ev
    exact (by decide : ¬Even (1:ℤ)) ev
  let L := lowerGenerator N
  have cL : L.val 1 0 = (N:ℤ) := by simp [L,lowerGenerator,lowerUnipotent]
  have dL : L.val 1 1 = 1 := by rfl
  have cg : (L*g).val 1 0 = (N:ℤ)*g.val 0 0 + g.val 1 0 := by
    change (L.val.val*g.val.val) 1 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,cL,dL,one_mul]
  have no : Odd (N:ℤ) := by exact_mod_cast odd
  exact cancel L g (test L (cL ▸ no)) (test _ (cg ▸ (no.mul oa).add_even ec))

end OggCES.J0.CubicCharacter

