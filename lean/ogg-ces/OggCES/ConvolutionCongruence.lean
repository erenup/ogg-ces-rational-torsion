module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Filtration
public import Mathlib.Tactic.NoncommRing

/-! Congruences for the convolution powers of a coalgebra functional. -/

@[expose] public section
noncomputable section

namespace OggCES.ConvolutionCongruence

open WithConv Coalgebra

variable {R C B : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [CommRing B] [Algebra R B]

/-- Every coordinate of the functional belongs to the ideal. -/
def InIdeal (I : Ideal B) (f : WithConv (C →ₗ[R] B)) : Prop := ∀ a : C, f a ∈ I

theorem InIdeal.mul {I J : Ideal B} {f g : WithConv (C →ₗ[R] B)}
    (hf : InIdeal I f) (hg : InIdeal J g) : InIdeal (I * J) (f * g) := by
  intro a
  rw [(ℛ R a).convMul_apply]
  exact (I * J).sum_mem fun i _ ↦ Ideal.mul_mem_mul (hf _) (hg _)

theorem InIdeal.add {I : Ideal B} {f g : WithConv (C →ₗ[R] B)}
    (hf : InIdeal I f) (hg : InIdeal I g) : InIdeal I (f + g) :=
  fun a ↦ I.add_mem (hf a) (hg a)

omit [Coalgebra R C] in
theorem InIdeal.mono {I J : Ideal B} {f : WithConv (C →ₗ[R] B)}
    (h : InIdeal I f) (le : I ≤ J) : InIdeal J f := fun a ↦ le (h a)

theorem inIdeal_zero (I : Ideal B) : InIdeal I (0 : WithConv (C →ₗ[R] B)) :=
  fun _ ↦ I.zero_mem

/-- On the square-zero layer, raising a point to its n-th power is multiplication by n. -/
theorem power_congruence {I : Ideal B} {x : WithConv (C →ₗ[R] B)}
    (hx : InIdeal I (x - 1)) (n : ℕ) :
    InIdeal I (x ^ n - 1) ∧ InIdeal (I * I) (x ^ n - 1 - n • (x - 1)) := by
  induction n with
  | zero =>
    simpa using And.intro (inIdeal_zero (R := R) (C := C) I)
      (inIdeal_zero (R := R) (C := C) (I * I))
  | succ n ih =>
    obtain ⟨hn, he⟩ := ih
    have hprod := hn.mul hx
    constructor
    · have eqn : x ^ (n+1) - 1 = ((x ^ n - 1) + (x - 1)) + (x ^ n - 1) * (x - 1) := by
        rw [pow_succ]; noncomm_ring
      rw [eqn]
      exact (hn.add hx).add (hprod.mono Ideal.mul_le_left)
    · have eqn : x ^ (n+1) - 1 - (n+1) • (x - 1) =
          (x ^ n - 1 - n • (x - 1)) + (x ^ n - 1) * (x - 1) := by
        rw [pow_succ, succ_nsmul]; noncomm_ring
      rw [eqn]
      exact he.add hprod

theorem InIdeal.square_of_torsion {I : Ideal B} {x : WithConv (C →ₗ[R] B)}
    {n : ℕ} (hx : InIdeal I (x - 1)) (hpow : x ^ n = 1) (hu : IsUnit (n : B)) :
    InIdeal (I * I) (x - 1) := by
  have h := (power_congruence hx n).2
  rw [hpow,sub_self,zero_sub] at h
  intro a
  apply ((I * I).unit_mul_mem_iff_mem hu).mp
  rw [← nsmul_eq_mul]
  exact (I * I).neg_mem_iff.mp (h a)

theorem InIdeal.powers_of_torsion {I : Ideal B} {x : WithConv (C →ₗ[R] B)}
    {n : ℕ} (hx : InIdeal I (x - 1)) (hpow : x ^ n = 1) (hu : IsUnit (n : B)) :
    ∀ k : ℕ, InIdeal (I ^ (k+1)) (x - 1) := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := ih.square_of_torsion hpow hu
    rw [← pow_add] at h
    exact h.mono (Ideal.pow_le_pow_right (by omega))

theorem eq_one_of_torsion {I : Ideal B} (hsep : (⨅ k : ℕ, I ^ k) = ⊥)
    {x : WithConv (C →ₗ[R] B)} {n : ℕ} (hx : InIdeal I (x - 1))
    (hpow : x ^ n = 1) (hu : IsUnit (n : B)) : x = 1 := by
  apply sub_eq_zero.mp
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  change (x - 1) a = 0
  apply Ideal.mem_bot.mp
  rw [← hsep, Ideal.mem_iInf]
  intro k
  cases k with
  | zero => simp
  | succ k => exact hx.powers_of_torsion hpow hu k a

end OggCES.ConvolutionCongruence
