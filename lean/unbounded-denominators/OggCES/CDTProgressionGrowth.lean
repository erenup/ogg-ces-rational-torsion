module
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.PSeries

/-! Divergence of the von Mangoldt prime sum in any invertible residue class
gives an explicit polynomial bound along a cofinal subsequence of its ordered
primes. This suffices for the sparse-prime variant of CDT's degree argument. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Filter Function ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- Along arbitrarily long initial segments, the k-th prime in a prescribed
invertible congruence class is at most (k+1)^4. No prime density estimate is
needed for this bound. -/
theorem progression_frequently_small {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ (p j : ZMod q) = a) ∧
      ∃ᶠ j in atTop, p j ≤ (j+1)^4 := by
  classical
  let P := fun p : ℕ ↦ p.Prime ∧ (p : ZMod q)=a
  have inf : (Set.ofPred P).Infinite := Nat.infinite_setOfPred_prime_and_eq_mod ha
  let p := Nat.nth P
  have mono : StrictMono p := Nat.nth_strictMono inf
  have mem (j : ℕ) : P (p j) := Nat.nth_mem_of_infinite inf _
  refine ⟨p,mono,mem,?_⟩
  by_contra! large
  let f (m : ℕ) : ℝ := (if m.Prime then residueClass a m else 0)/m
  have dvg : ¬Summable f := not_summable_residueClass_prime_div ha
  apply dvg
  have eqn (j : ℕ) : f (p j) = Real.log (p j)/(p j) := by
    obtain ⟨h,e⟩ := mem j
    simp [f,h,residueClass,e,vonMangoldt_apply_prime h]
  have major : Summable (fun j : ℕ ↦ (2:ℝ) * (1/(j+1:ℝ)^2)) := by
    have h : Summable (fun j : ℕ ↦ (1:ℝ)/(j:ℝ)^2) := (Real.summable_one_div_nat_pow).mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h).mul_left 2
  have conv : Summable (fun j ↦ f (p j)) := by
    apply Summable.of_norm_bounded_eventually major
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [large] with j hj
    have pos : 0<(p j:ℝ) := by exact_mod_cast (mem j).1.pos
    have l : 0 ≤ Real.log (p j) := Real.log_nonneg (by exact_mod_cast (mem j).1.one_le)
    rw [eqn,Real.norm_eq_abs,abs_of_nonneg (div_nonneg l pos.le)]
    have bound : (j+1:ℝ)^4 ≤ (p j:ℝ) := by exact_mod_cast hj.le
    have rs := Real.sq_sqrt pos.le
    have root := Real.sqrt_pos.mpr pos
    have power : (j+1:ℝ)^2 ≤ Real.sqrt (p j) := by nlinarith [sq_nonneg ((j:ℝ)+1)]
    have logb := Real.log_le_sub_one_of_pos root
    rw [Real.log_sqrt pos.le] at logb
    calc
      _ ≤ (2*Real.sqrt (p j))/(p j) := by gcongr; linarith
      _ = 2 * (1/Real.sqrt (p j)) := by field_simp [pos.ne',root.ne']; nlinarith
      _ ≤ _ := by gcongr
  have off (m : ℕ) (absent : m ∉ Set.range p) : f m=0 := by
    by_contra h
    have hm : m ∈ Function.support f := h
    rw [show Function.support f=Set.ofPred P from support_residueClass_prime_div a] at hm
    exact absent (Nat.subset_range_nth hm)
  exact (mono.injective.hasSum_iff off).mp conv.hasSum |>.summable

end OggCES.CDT
