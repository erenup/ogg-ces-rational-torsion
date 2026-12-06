module

public import OggCES.DeterminantLifts
public import OggCES.CompletedModularAction

/-! Conjugating a compatible family of modular matrices by the
cyclotomic determinant at all its finite levels. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal

theorem matrix_class_iff (N : ℕ+) (g h : SL(2,ℤ)) :
    QuotientGroup.mk' (Gamma N) g = QuotientGroup.mk' (Gamma N) h ↔ reduceSL N g = reduceSL N h := by
  change QuotientGroup.mk' (reduceSL N).ker g = QuotientGroup.mk' (reduceSL N).ker h ↔ _
  exact (QuotientGroup.kerLift_injective (reduceSL N)).eq_iff.symm

private theorem common_residue {N : ℕ} {d : (ZMod N)ˣ} {g g' h h' : SL(2,ℤ)}
    (eqn : reduceSL N g = reduceSL N g') (a : determinantConjugate d g h) (b : determinantConjugate d g' h') :
    reduceSL N h = reduceSL N h' := by
  have e (i j : Fin 2) : (g i j : ZMod N) = g' i j := congrArg (fun m : SL(2,ZMod N) ↦ m i j) eqn
  obtain ⟨a0,a1,a2,a3⟩ := a
  obtain ⟨b0,b1,b2,b3⟩ := b
  ext i j
  change (h i j : ZMod N) = h' i j
  fin_cases i <;> fin_cases j
  · exact a0.symm.trans ((e 0 0).trans b0)
  · exact a1.symm.trans ((congrArg (d.val * ·) (e 0 1)).trans b1)
  · apply d.isUnit.mul_right_inj.mp
    exact a2.symm.trans ((e 1 0).trans b2)
  · exact a3.symm.trans ((e 1 1).trans b3)

private theorem determinant_below {n m : ℕ+} (p : (n:ℕ) ∣ (m:ℕ))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) {g h : SL(2,ℤ)}
    (rel : determinantConjugate (levelDeterminant m σ) g h) :
    determinantConjugate (levelDeterminant n σ) g h := by
  have phase : ZMod.castHom p (ZMod n) (levelDeterminant m σ).val = (levelDeterminant n σ).val :=
    congrArg Units.val (levelDeterminant_compatible p σ)
  obtain ⟨a,b,c,d⟩ := rel
  exact ⟨by simpa using congrArg (ZMod.castHom p (ZMod n)) a,
    by simpa only [map_intCast,map_mul,phase] using congrArg (ZMod.castHom p (ZMod n)) b,
    by simpa only [map_intCast,map_mul,phase] using congrArg (ZMod.castHom p (ZMod n)) c,
    by simpa using congrArg (ZMod.castHom p (ZMod n)) d⟩

theorem determinantConjugate.eq_reduce {N : ℕ} {d : (ZMod N)ˣ} {g h h' : SL(2,ℤ)}
    (a : determinantConjugate d g h) (b : determinantConjugate d g h') :
    reduceSL N h = reduceSL N h' := common_residue rfl a b

theorem liftAt_represents (s : completedGroup) (N : ℕ+) : QuotientGroup.mk' (Gamma N) (liftAt s N) = s.val N :=
  (QuotientGroup.mk'_surjective (Gamma N) (s.val N)).choose_spec

def determinantLiftAt (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (s : completedGroup) (N : ℕ+) : SL(2,ℤ) :=
  (exists_determinant_lift N.property.ne' (levelDeterminant N σ) (liftAt s N)).choose

theorem determinantLiftAt_spec (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (s : completedGroup) (N : ℕ+) :
    determinantConjugate (levelDeterminant N σ) (liftAt s N) (determinantLiftAt σ s N) :=
  (exists_determinant_lift N.property.ne' (levelDeterminant N σ) (liftAt s N)).choose_spec

/-- The conjugated matrices form an actual element of the congruence
completion, including the composite moduli. -/
def determinantTwist (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (s : completedGroup) : completedGroup :=
  ⟨fun N ↦ QuotientGroup.mk' (Gamma N) (determinantLiftAt σ s N), fun n m p ↦ by
    change QuotientGroup.mk' (Gamma n) (determinantLiftAt σ s m) = QuotientGroup.mk' (Gamma n) (determinantLiftAt σ s n)
    apply (matrix_class_iff n _ _).mpr
    apply common_residue _ (determinant_below p σ (determinantLiftAt_spec σ s m)) (determinantLiftAt_spec σ s n)
    exact (matrix_class_iff n _ _).mp ((represents_below s p (liftAt_represents s m)).trans (liftAt_represents s n).symm)⟩

end OggCES.J0.CongruenceFourier

