import OggCES.LevelOne
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Divisor classes and units on a punctured projective line

Use the affine coordinate for which the marked rational point is infinity.
A finite divisor determines a unique divisor of degree zero on the complete
line by appending the negative of its degree at infinity. Other removed
points can have arbitrary residue degree over the coefficient field.
-/

section

namespace OggCES.LevelOne

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

/-- The finite coordinates of the divisor of a nonzero rational function. -/
noncomputable def affineDivisor (K : Type*) [Field K] [DecidableEq K] :
    Additive (RatFunc K)ˣ →+ (FinitePoint K →₀ ℤ) where
  toFun f := by
    classical
    let u := (f.toMul : RatFunc K)
    let s := (normalizedFactors u.num).toFinset ∪ (normalizedFactors u.denom).toFinset
    refine Finsupp.onFinset (s.subtype _) (fun P ↦ finiteOrder u P.val) ?_
    intro P hP
    apply Finset.mem_subtype.mpr
    by_contra h
    simp only [s, Finset.mem_union, Multiset.mem_toFinset, not_or] at h
    exact hP (by simp [finiteOrder, Multiset.count_eq_zero_of_notMem h.1,
      Multiset.count_eq_zero_of_notMem h.2])
  map_zero' := by ext P; change finiteOrder 1 _ = 0; simp [finiteOrder]
  map_add' f g := by ext P; exact finiteOrder_mul P.val f.toMul.ne_zero g.toMul.ne_zero

@[simp] theorem affineDivisor_apply (f : (RatFunc K)ˣ) (P : FinitePoint K) :
    affineDivisor K (Additive.ofMul f) P = finiteOrder (f : RatFunc K) P.val := rfl

theorem affineDivisor_surjective : Function.Surjective (affineDivisor K) := by
  intro D
  obtain ⟨f, hf, _⟩ := degree_zero_divisor_is_principal D _ (add_neg_cancel _)
  exact ⟨Additive.ofMul f, Finsupp.ext hf⟩

/-- The group of degree-zero divisors on the line modulo principal divisors,
in the closed-point coordinates above, has a single element. -/
theorem degreeZeroClassGroup_subsingleton :
    Subsingleton ((FinitePoint K →₀ ℤ) ⧸ (affineDivisor K).range) :=
  QuotientAddGroup.subsingleton_iff.mpr (AddMonoidHom.range_eq_top.mpr affineDivisor_surjective)

/-- Removing infinity and any set of finite closed points gives the full
unit-times-power statement on the remaining open curve. Here `keep P`
means that the finite point `P` belongs to that open curve. -/
theorem unit_mul_pow_on_open (keep : FinitePoint K → Prop) (n : ℕ) (f : (RatFunc K)ˣ)
    (hdiv : ∀ P, keep P → (n : ℤ) ∣ finiteOrder (f : RatFunc K) P.val) :
    ∃ u h : (RatFunc K)ˣ, (∀ P, keep P → finiteOrder (u : RatFunc K) P.val = 0) ∧
      f = u * h ^ n := by
  let d := affineDivisor K (Additive.ofMul f)
  let e := d.mapRange (fun a ↦ a / (n : ℤ)) (Int.zero_ediv _)
  obtain ⟨g, hg⟩ := affineDivisor_surjective (K := K) e
  let v := Additive.ofMul f - n • g
  refine ⟨v.toMul, g.toMul, ?_, ?_⟩
  · intro P hP
    change affineDivisor K v P = 0
    simp only [v, map_sub, map_nsmul, hg, Finsupp.sub_apply, Finsupp.smul_apply,
      affineDivisor_apply, e, Finsupp.mapRange_apply, d, nsmul_eq_mul]
    rw [Int.mul_ediv_cancel' (hdiv P hP)]
    simp
  · change Additive.toMul (Additive.ofMul f) = (v + n • g).toMul
    rw [show v + n • g = Additive.ofMul f from sub_add_cancel _ _]

end OggCES.LevelOne
