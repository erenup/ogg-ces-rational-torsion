import OggCES.CubicDescentSubgroup

/-! # Integral representatives for fractional translations at a squared prime of the level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceSubgroup Matrix
open scoped MatrixGroups

/-- The integral matrix representing translation by 3j/r after clearing its denominator. -/
def clearedTranslation (r : ℕ) (j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(r : ℤ), 3 * j; 0, r]

/-- The equality of fractional translations and the diagonal residues at r. -/
structure IsTwistBranch (r : ℕ) (j k : ℤ) (g h : SL(2, ℤ)) : Prop where
  commutes : clearedTranslation r j * g.val = h.val * clearedTranslation r k
  lowerLeft : h 1 0 = g 1 0
  upperLeft : (h 0 0 : ZMod r) = (g 0 0 : ZMod r)
  lowerRight : (h 1 1 : ZMod r) = (g 1 1 : ZMod r)

private theorem exists_twist_branch {M r : ℕ} (g : descentSubgroup M 3)
    (u v C t : ℤ) (hc : g.val 1 0 = (r : ℤ)^2 * C)
    (ht : u * g.val 1 1 - v * g.val 0 0 = (r : ℤ) * t) :
    ∃ h : descentSubgroup M 3, IsTwistBranch r u v g.val h.val := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  change u * d - v * a = _ at ht
  change c = _ at hc
  have det : a * d - b * c = 1 := (det_fin_two g.val.val).symm.trans g.val.property
  let h : SL(2, ℤ) := ⟨!![a + 3*u*r*C, b + 3*t - 9*u*v*C; c, d - 3*v*r*C], by
    rw [det_fin_two_of, hc]
    rw [hc] at det
    linear_combination det + 3 * (r : ℤ) * C * ht⟩
  have mem : h ∈ descentSubgroup M 3 := by
    constructor
    · exact g.property.1
    · change (((b + 3*t - 9*u*v*C : ℤ)) : ZMod 3) = 0
      have hb : (b : ZMod 3) = 0 := g.property.2
      push_cast
      simp [hb, show (3 : ZMod 3) = 0 by decide, show (9 : ZMod 3) = 0 by decide]
  refine ⟨⟨h, mem⟩, ?_, rfl, ?_, ?_⟩
  · have mat : g.val.val = !![a, b; c, d] := g.val.val.eta_fin_two
    rw [mat]
    change !![(r : ℤ), 3*u; 0, r] * !![a, b; c, d] =
      !![a + 3*u*r*C, b + 3*t - 9*u*v*C; c, d - 3*v*r*C] * !![(r : ℤ), 3*v; 0, r]
    simp only [Matrix.mul_fin_two, zero_mul, mul_zero, add_zero, zero_add, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
    linear_combination 3 * ht
  · change ((a + 3*u*r*C : ℤ) : ZMod r) = (a : ZMod r)
    simp
  · change ((d - 3*v*r*C : ℤ) : ZMod r) = (d : ZMod r)
    simp

/-- At r² ∣ M the translations by 3j/r are permuted by every γ in Γ₀(M) ∩ Γ⁰(3).
Each term is represented by an integral matrix in the same subgroup. -/
theorem twist_branches {M r : ℕ} (prime : r.Prime) (level : r^2 ∣ M)
    (g : descentSubgroup M 3) :
    ∃ π : Equiv.Perm (ZMod r), ∃ h : ZMod r → descentSubgroup M 3,
      ∀ j, IsTwistBranch r j.val (π j).val g.val (h j).val := by
  let _ : Fact r.Prime := ⟨prime⟩
  have dc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1)
  obtain ⟨C, hc⟩ := (show (r : ℤ)^2 ∣ (M : ℤ) by exact_mod_cast level).trans dc
  have cz : (g.val 1 0 : ZMod r) = 0 := by rw [hc]; simp
  have det := congrArg (Int.cast (R := ZMod r)) ((det_fin_two g.val.val).symm.trans g.val.property)
  have ad : (g.val 0 0 : ZMod r) * (g.val 1 1 : ZMod r) = 1 := by simpa [cz] using det
  let d : ZMod r := g.val 1 1
  have nd : d ≠ 0 := by intro z; change (g.val 0 0 : ZMod r) * d = 1 at ad; simp [z] at ad
  let π := Equiv.mulRight₀ (d^2) (pow_ne_zero 2 nd)
  have rep (j : ZMod r) : ∃ h : descentSubgroup M 3,
      IsTwistBranch r j.val (π j).val g.val h.val := by
    have div : (r : ℤ) ∣ (j.val : ℤ) * g.val 1 1 - ((π j).val : ℤ) * g.val 0 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      change j * d - (j * d^2) * (g.val 0 0 : ZMod r) = 0
      change (g.val 0 0 : ZMod r) * d = 1 at ad
      linear_combination -j * d * ad
    obtain ⟨t, ht⟩ := div
    exact exists_twist_branch g _ _ C t hc ht
  choose h hh using rep
  exact ⟨π, h, hh⟩

end OggCES.J0.CubicDescent

