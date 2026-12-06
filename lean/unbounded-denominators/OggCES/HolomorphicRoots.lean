module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Holomorphic roots on the upper half plane and their character

A nowhere-zero holomorphic function on the upper half plane has a global
holomorphic root of every positive order. When its power is invariant, the
root transforms by a character into the finite group of roots of unity.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0

open UpperHalfPlane Set Filter
open scoped Manifold Topology

/-- On the upper half plane a continuous branch of an n-th root is
holomorphic, since the derivative of the power map at its values is nonzero. -/
theorem exists_holomorphic_root {f : ℍ → ℂ} (hol : MDiff f) (nz : ∀ z, f z ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ R : ℍ → ℂ, MDiff R ∧ (∀ z, R z ≠ 0) ∧ ∀ z, R z ^ n = f z := by
  have simply : IsSimplyConnected (univ : Set ℍ) := by
    have : ContractibleSpace (univ : Set ℍ) := (Homeomorph.Set.univ ℍ).contractibleSpace_iff.mpr inferInstance
    exact inferInstanceAs (SimplyConnectedSpace _)
  obtain ⟨R,hR,pow⟩ := Complex.exists_continuousOn_pow_eq simply isOpen_univ (MDifferentiable.continuous hol).continuousOn
    (fun ⟨z,_,h⟩ ↦ nz z h) hn.ne'
  have cont := continuousOn_univ.mp hR
  have nonzero (z : ℍ) : R z ≠ 0 := by
    intro h
    exact nz z (by rw [← pow z, h, zero_pow hn.ne'])
  refine ⟨R,fun z ↦ mdifferentiableAt_iff.mpr ?_,nonzero,pow⟩
  have hc := cont.continuousAt.comp (mdifferentiableAt_ofComplex z.im_pos).continuousAt
  have hf := (mdifferentiableAt_iff.mp (hol z)).hasDerivAt
  have hp := hasDerivAt_pow n ((R ∘ ofComplex) (z : ℂ))
  apply (HasDerivAt.of_comp_left hc hp hf ?_ ?_).differentiableAt
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (nonzero _))
  · exact Eventually.of_forall fun x ↦ pow (ofComplex x)

variable {Γ : Type*} [Group Γ] [MulAction Γ ℍ] [ContinuousConstSMul Γ ℍ]
    {n : ℕ} [NeZero n] {f R : ℍ → ℂ}

omit [ContinuousConstSMul Γ ℍ] [NeZero n] in
theorem root_ratio_pow (pow : ∀ z, R z ^ n = f z) (hnz : ∀ z, f z ≠ 0)
    (inv : ∀ (g : Γ) z, f (g • z) = f z) (g : Γ) (z : ℍ) :
    (R (g • z) / R z)^n = 1 := by rw [div_pow,pow,pow,inv,div_self (hnz z)]

private theorem root_ratio_const (hR : Continuous R) (nz : ∀ z, R z ≠ 0)
    (pow : ∀ z, R z ^ n = f z) (hnz : ∀ z, f z ≠ 0)
    (inv : ∀ (g : Γ) z, f (g • z) = f z) (g : Γ) (z w : ℍ) :
    R (g • z) / R z = R (g • w) / R w := by
  apply isPreconnected_univ.constant_of_mapsTo (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.isDiscrete
    ((hR.comp (continuous_const_smul g)).div hR nz).continuousOn _ (mem_univ z) (mem_univ w)
  exact fun x _ ↦ (Polynomial.mem_nthRootsFinset (NeZero.pos n) 1).mpr (root_ratio_pow pow hnz inv g x)

/-- Character of the transformation of a root under a group leaving its
power invariant. It is computed by evaluation at i. -/
def holomorphicRootCharacter (hR : Continuous R) (nz : ∀ z, R z ≠ 0)
    (pow : ∀ z, R z ^ n = f z) (hnz : ∀ z, f z ≠ 0)
    (inv : ∀ (g : Γ) z, f (g • z) = f z) : Γ →* rootsOfUnity n ℂ where
  toFun g := rootsOfUnity.mkOfPowEq _ (root_ratio_pow pow hnz inv g I)
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change R ((1 : Γ) • I) / R I = 1
    rw [one_smul, div_self (nz I)]
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change R ((g*h) • I) / R I = R (g • I) / R I * (R (h • I) / R I)
    rw [mul_smul, root_ratio_const hR nz pow hnz inv g I (h • I)]
    field_simp [nz]

/-- The kernel is exactly the subgroup that preserves the root itself. -/
theorem mem_rootCharacter_ker (hR : Continuous R) (nz : ∀ z, R z ≠ 0)
    (pow : ∀ z, R z ^ n = f z) (hnz : ∀ z, f z ≠ 0)
    (inv : ∀ (g : Γ) z, f (g • z) = f z) (g : Γ) :
    g ∈ (holomorphicRootCharacter hR nz pow hnz inv).ker ↔ ∀ z, R (g • z) = R z := by
  change rootsOfUnity.mkOfPowEq _ (root_ratio_pow pow hnz inv g I) = 1 ↔ _
  constructor
  · intro h z
    have hi := congrArg (fun a : rootsOfUnity n ℂ ↦ (a.val : ℂ)) h
    change R (g • I) / R I = 1 at hi
    exact (div_eq_one_iff_eq (nz z)).mp ((root_ratio_const hR nz pow hnz inv g z I).trans hi)
  · intro h
    apply Subtype.ext
    apply Units.ext
    change R (g • I) / R I = 1
    rw [h, div_self (nz I)]

/-- A nonvanishing invariant holomorphic function admits a holomorphic
root on a subgroup of finite index, with its transformation character. -/
theorem exists_holomorphic_root_character (hol : MDiff f) (nz : ∀ z, f z ≠ 0)
    (inv : ∀ (g : Γ) z, f (g • z) = f z) :
    ∃ (R : ℍ → ℂ) (χ : Γ →* rootsOfUnity n ℂ), MDiff R ∧ (∀ z, R z ^ n = f z) ∧
      (∀ g z, R (g • z) = (χ g : ℂˣ) * R z) ∧ χ.ker.FiniteIndex := by
  obtain ⟨R,holR,nzR,pow⟩ := exists_holomorphic_root hol nz (NeZero.pos n)
  let χ := holomorphicRootCharacter (MDifferentiable.continuous holR) nzR pow nz inv
  refine ⟨R,χ,holR,pow,fun g z ↦ ?_,inferInstance⟩
  have eqn := root_ratio_const (MDifferentiable.continuous holR) nzR pow nz inv g z I
  exact (div_eq_iff (nzR z)).mp eqn

end OggCES.J0
