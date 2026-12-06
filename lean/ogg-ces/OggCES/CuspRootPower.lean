import OggCES.FiniteRootBounds

/-! # Powers of meromorphic cusp roots -/

noncomputable section

namespace OggCES.J0.PadicDisc.CuspRoot

open UpperHalfPlane ModularForm Filter TraceCongruence
open scoped MatrixGroups Topology

/-- Raising a cusp root of degree k*n to its k-th power gives a cusp root
of degree n with the same parameter and with its germ raised to that power. -/
def powFactor {n k : ℕ} {f : ℂ → ℂ} (R : CuspRoot (k*n) f) : CuspRoot n f where
  root := R.root^k
  normal := by simpa only [zpow_natCast] using R.normal.zpow (n := (k : ℤ))
  power := fun z ↦ by rw [← pow_mul]; exact R.power z
  nonzero := by obtain ⟨z,h⟩ := R.nonzero; exact ⟨z,pow_ne_zero k h⟩
  group := R.group
  finiteIndex := R.finiteIndex
  invariant := fun g hg z ↦ congrArg (·^k) (R.invariant g hg z)
  cusps := by
    intro g
    obtain ⟨w,pos,H,mer,values⟩ := R.cusps g
    refine ⟨w,pos,H^k,mer.pow k,fun z ↦ ?_⟩
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one,Pi.pow_apply] using
      congrArg (·^k) (values z)
  width := R.width
  width_pos := R.width_pos
  germ := R.germ^k
  meromorphic_germ := R.meromorphic_germ.pow k
  at_infinity := fun z ↦ congrArg (·^k) (R.at_infinity z)

@[simp] theorem powFactor_root {n k : ℕ} {f : ℂ → ℂ} (R : CuspRoot (k*n) f) :
    R.powFactor.root = R.root^k := rfl

end OggCES.J0.PadicDisc.CuspRoot
