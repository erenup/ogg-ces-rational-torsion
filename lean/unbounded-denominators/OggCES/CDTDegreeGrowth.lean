module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.LinearDisjoint

/-! The numerical implication of Calegari–Dimitrov–Tang, Proposition 4.3.5.
Bertrand's postulate supplies disjoint intervals of primes, so no prime
number theorem is needed. The modular-function degree bounds and the
independence of the dilates are separate mathematical inputs. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Filter
open scoped Topology

private theorem iterated_doubling (d : ℕ → ℕ)
    (double : ∀ N p, 0 < N → p.Prime → ¬p ∣ 2*N → 1 < d N → 2*d N ≤ d (N*p))
    {N : ℕ} (hN : 0 < N) (exception : 1 < d N) (k : ℕ) :
    ∃ M : ℕ, 0 < M ∧ 2^k*d N ≤ d M ∧
      Real.log M ≤ Real.log N + (k:ℝ) * (Real.log (2*N) + k*Real.log 2) ∧
      ∀ p : ℕ, p.Prime → p ∣ 2*M → p ≤ 2^k*(2*N) := by
  induction k with
  | zero =>
    exact ⟨N,hN,by simp,by simp,fun p _ hd ↦ by simpa using Nat.le_of_dvd (by omega : 0 < 2*N) hd⟩
  | succ k ih =>
    obtain ⟨M,hm,lb,hlog,prime_bound⟩ := ih
    let B := 2^k*(2*N)
    have pos : 0 < B := by dsimp [B]; positivity
    obtain ⟨p,hp,ltp,ub⟩ := Nat.exists_prime_lt_and_le_two_mul B pos.ne'
    have nd : ¬p ∣ 2*M := fun h ↦ (Nat.not_lt_of_ge (prime_bound p hp h)) ltp
    have exc : 1 < d M := by
      have : d N ≤ 2^k * d N := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have next := double M p hm hp nd exc
    have ceiling : p ≤ 2^(k+1)*(2*N) := by simpa only [B,pow_succ] using (show p ≤ 2^k*2*(2*N) by simpa [B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ub)
    have rp : Real.log (p:ℝ) ≤ (k+1:ℕ)*Real.log 2 + Real.log (2*N) := by
      have h := Real.log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ)) (show (p:ℝ) ≤ ((2^(k+1)*(2*N):ℕ):ℝ) by exact_mod_cast ceiling)
      push_cast at h
      rwa [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
    refine ⟨M*p,Nat.mul_pos hm hp.pos,?_,?_,?_⟩
    · calc
        _ = 2 * (2^k*d N) := by ring
        _ ≤ 2*d M := by omega
        _ ≤ _ := next
    · push_cast
      rw [Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hp.ne_zero)]
      push_cast at rp
      have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) htwo]
    · intro q hq div
      rw [← Nat.mul_assoc] at div
      rcases hq.dvd_mul.mp div with h | h
      · exact le_trans (prime_bound q hq h) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
      · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]

/-- If the relative degrees have a logarithmic upper bound and double at
each new good prime whenever they exceed one, no level has excess degree. -/
theorem no_excess_degree (d : ℕ → ℕ)
    (double : ∀ N p, 0 < N → p.Prime → ¬p ∣ 2*N → 1 < d N → 2*d N ≤ d (N*p))
    (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → (d N : ℝ) ≤ C * (1 + Real.log N))
    {N : ℕ} (hN : 0 < N) : d N ≤ 1 := by
  by_contra! exc
  obtain ⟨C,hC,upper⟩ := bound
  have growth (k : ℕ) : (2:ℝ)^k ≤ C * (1 + Real.log N + (k:ℝ) * (Real.log (2*N) + k*Real.log 2)) := by
    obtain ⟨M,hm,lo,hi,_⟩ := iterated_doubling d double hN exc k
    have lb : 2^k ≤ d M := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < d N)) lo
    have lb' : (2:ℝ)^k ≤ d M := by exact_mod_cast lb
    exact lb'.trans ((upper M hm).trans (mul_le_mul_of_nonneg_left (by linarith) hC))
  have dec (m : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : 1 < (2:ℝ))
  have limit : Tendsto (fun k : ℕ ↦ C * (1 + Real.log N + (k:ℝ)*(Real.log (2*N) + k*Real.log 2)) / 2^k) atTop (𝓝 0) := by
    have h := (((dec 0).const_mul (C*(1 + Real.log N))).add ((dec 1).const_mul (C*Real.log (2*N)))).add
      ((dec 2).const_mul (C*Real.log 2))
    convert h using 1
    · ext k
      ring
    · simp
  obtain ⟨k,hk⟩ := (limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  exact (not_lt_of_ge ((le_div_iff₀ (by positivity : (0:ℝ)<2^k)).mpr (by simpa using growth k))) hk

/-- The algebraic doubling step of CDT §4.3. A dilate strictly outside
the compositum contributes at least a quadratic extension. Linear
disjointness identifies the old degree after adjoining the new level. -/
theorem degree_double_of_new_element {K L : Type*} [Field K] [Field L] [Algebra K L]
    (R B C : IntermediateField K L) [FiniteDimensional K C] (incl : R ⊔ B ≤ C)
    (disjoint : R.LinearDisjoint B) {x : L} (hx : x ∈ C) (new : x ∉ R ⊔ B) :
    2 * (Module.finrank K R * Module.finrank K B) ≤ Module.finrank K C := by
  have lt : Module.finrank K (R ⊔ B : IntermediateField K L) < Module.finrank K C := by
    by_contra! rev
    exact new ((IntermediateField.eq_of_le_of_finrank_le incl rev).symm ▸ hx)
  obtain ⟨m,hm⟩ := IntermediateField.finrank_dvd_of_le_right incl
  have two : 2 ≤ m := by
    by_contra! small
    interval_cases m <;> simp_all
  rw [← disjoint.finrank_sup,hm,mul_comm 2]
  exact Nat.mul_le_mul_left _ two

/-- A logarithmic upper bound on the relative degree and new elements in
linearly disjoint level extensions force equality of the two fields. -/
theorem field_equality_of_degree_growth {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M R : ℕ → IntermediateField K L) [∀ n, FiniteDimensional K (R n)] (incl : ∀ n, M n ≤ R n)
    (double : ∀ N p, 0 < N → p.Prime → ¬p ∣ 2*N →
      M N ≠ R N → 2*(Module.finrank K (R N)/Module.finrank K (M N)) ≤
        Module.finrank K (R (N*p))/Module.finrank K (M (N*p)))
    (upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      (Module.finrank K (R N) : ℝ) ≤ C*(1+Real.log N)*(Module.finrank K (M N):ℝ))
    {N : ℕ} (hN : 0 < N) : M N = R N := by
  let d (n : ℕ) := Module.finrank K (R n)/Module.finrank K (M n)
  have hpos (n : ℕ) : 0 < Module.finrank K (M n) := by
    let i := IntermediateField.inclusion (incl n)
    have : FiniteDimensional K (M n) := FiniteDimensional.of_injective i.toLinearMap i.injective
    exact Module.finrank_pos
  have deg (n : ℕ) : d n * Module.finrank K (M n) = Module.finrank K (R n) :=
    Nat.div_mul_cancel (IntermediateField.finrank_dvd_of_le_right (incl n))
  apply IntermediateField.eq_of_le_of_finrank_le (incl N)
  rw [← deg N]
  conv_rhs => rw [← one_mul (Module.finrank K (M N))]
  apply Nat.mul_le_mul_right
  apply no_excess_degree d _ _ hN
  · intro n p hn hp nd exc
    apply double n p hn hp nd
    intro same
    have h : d n = 1 := by dsimp [d]; rw [← same,Nat.div_self (hpos n)]
    omega
  · obtain ⟨C,hC,bd⟩ := upper
    refine ⟨C,hC,fun n hn ↦ ?_⟩
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < Module.finrank K (M n) by exact_mod_cast hpos n)).mp
    rw [← Nat.cast_mul,deg]
    exact bd n hn

end OggCES.CDT
