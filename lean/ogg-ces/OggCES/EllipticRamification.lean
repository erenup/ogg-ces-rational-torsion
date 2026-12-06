import OggCES.LevelComparison
import OggCES.GammaZeroDescent
import Mathlib.NumberTheory.Modular
import Mathlib.GroupTheory.Index

/-! # Ramification indices in the upper half-plane

At a point of the upper half-plane the index of stabilizers for a subgroup
inclusion containing −I is at most three. This supplies the numerical bound
in open-divisor descent whenever orders pull back with these indices.
-/

section

namespace OggCES.J0

open UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular

private def BoundedStabilizer (z : ℍ) : Prop :=
  ∃ s : Finset SL(2,ℤ), s.card ≤ 6 ∧ ∀ g, g • z = z → g ∈ s

private theorem transport_stabilizer (z : ℍ) (g : SL(2,ℤ))
    (hb : BoundedStabilizer (g • z)) : BoundedStabilizer z := by
  classical
  obtain ⟨s, hs, cov⟩ := hb
  refine ⟨s.image (fun a ↦ g⁻¹ * a * g), Finset.card_image_le.trans hs, ?_⟩
  intro h hh
  apply Finset.mem_image.mpr
  refine ⟨g*h*g⁻¹, cov _ ?_, ?_⟩
  · simp [mul_smul, hh]
  · group

private theorem bounded_stabilizer (z : ℍ) : BoundedStabilizer z := by
  classical
  have rho : BoundedStabilizer ρ := by
    refine ⟨_, ?_, fun g h ↦ stabilizer_ρ.mp h⟩
    decide
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  apply transport_stabilizer z g
  by_cases hi : g • z = I
  · rw [hi]
    refine ⟨_, ?_, fun k h ↦ stabilizer_I.mp h⟩
    decide
  by_cases hρ : g • z = ρ
  · rwa [hρ]
  by_cases hρ' : g • z = (1 : ℝ) +ᵥ ρ
  · rw [hρ', ← modular_T_smul]
    exact transport_stabilizer _ T⁻¹ (by simpa using rho)
  refine ⟨{1, -1}, by decide, fun a h ↦ ?_⟩
  simpa using stabilizer_of_ne hg h hi hρ hρ'

/-- Relative index of the two stabilizers at z. -/
noncomputable def openRamificationIndex (z : ℍ) (H G : Subgroup SL(2,ℤ)) : ℕ :=
  (H ⊓ MulAction.stabilizer SL(2,ℤ) z).relIndex (G ⊓ MulAction.stabilizer SL(2,ℤ) z)

theorem openRamificationIndex_bounds (z : ℍ) (H G : Subgroup SL(2,ℤ))
    (incl : H ≤ G) (negId : (-1 : SL(2,ℤ)) ∈ H) :
    0 < openRamificationIndex z H G ∧ openRamificationIndex z H G ≤ 3 := by
  classical
  let B := G ⊓ MulAction.stabilizer SL(2,ℤ) z
  let A := (H ⊓ MulAction.stabilizer SL(2,ℤ) z).subgroupOf B
  obtain ⟨s, hs, cover⟩ := bounded_stabilizer z
  let emb (b : B) : s := ⟨b.1, cover _ b.2.2⟩
  have inj : Function.Injective emb := fun _ _ he ↦ Subtype.ext <| congrArg (fun b : s ↦ b.val) he
  let _ : Finite B := Finite.of_injective emb inj
  have size : Nat.card B ≤ 6 := (Nat.card_le_card_of_injective emb inj).trans (by simpa using hs)
  have negFix : (-1 : SL(2,ℤ)) • z = z := by simp
  let a : A := ⟨⟨-1, incl negId, negFix⟩, negId, negFix⟩
  have ne : a ≠ 1 := by
    intro he
    have ee := congrArg (fun k : A ↦ k.val.val 0 0) he
    norm_num [a] at ee
  let _ : Nontrivial A := ⟨⟨a,1,ne⟩⟩
  have two : 2 ≤ Nat.card A := Finite.one_lt_card
  have ord := A.card_mul_index
  change 0 < A.index ∧ A.index ≤ 3
  exact ⟨Nat.pos_of_ne_zero A.index_ne_zero_of_finite, by nlinarith only [ord, size, Nat.mul_le_mul_right A.index two]⟩

/-- The two groups occurring in descent along z ↦ rz. -/
theorem descent_ramification_bounds (M r : ℕ) (z : ℍ) :
    let e := openRamificationIndex z (descentSubgroup M r) (CongruenceSubgroup.Gamma0 M)
    0 < e ∧ e ≤ 3 := by
  apply openRamificationIndex_bounds
  · exact fun _ h ↦ h.1
  · exact ⟨CongruenceSubgroup.Gamma0_mem.mpr (by simp), by simp⟩

namespace LargePrime

/-- The geometric order comparison for the map z ↦ rz, with the actual
relative stabilizer index. Its coprimality to ℓ ≥ 5 follows in Lean. -/
structure ModularPullbackOrders {F Y F' Y' : Type*}
    [AddCommGroup F] [AddCommGroup Y] [AddCommGroup F'] [AddCommGroup Y']
    (M r : ℕ) (v : F →+ Y) (v' : F' →+ Y') (pull : F →+ F') where
  Point : Type
  coords : Y ≃+ (Point →₀ ℤ)
  onDivisors : Y →+ Y'
  compatible : ∀ f, v' (pull f) = onDivisors (v f)
  above : ∀ x : Point, ∃ (z : ℍ) (w : Y' →+ ℤ), ∀ d,
    w (onDivisors d) =
      (openRamificationIndex z (descentSubgroup M r) (CongruenceSubgroup.Gamma0 M) : ℤ) * coords d x

def ModularPullbackOrders.toPullbackOrders {F Y F' Y' : Type*}
    [AddCommGroup F] [AddCommGroup Y] [AddCommGroup F'] [AddCommGroup Y']
    {M r : ℕ} {v : F →+ Y} {v' : F' →+ Y'} {pull : F →+ F'} (D : ModularPullbackOrders M r v v' pull) :
    PullbackOrders v v' pull where
  Point := D.Point
  coords := D.coords
  onDivisors := D.onDivisors
  compatible := D.compatible
  above x := by
    obtain ⟨z,w,hw⟩ := D.above x
    exact ⟨_, w, (descent_ramification_bounds M r z).1, (descent_ramification_bounds M r z).2, hw⟩

end LargePrime

end OggCES.J0
