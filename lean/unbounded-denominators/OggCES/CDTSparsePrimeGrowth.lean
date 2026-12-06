module
public import OggCES.CDTProgressionGrowth
public import OggCES.CDTDegreeGrowth

/-! A fixed invertible progression gives enough distinct good primes for
the logarithmic degree bound to contradict repeated doubling. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Filter Function Finset
open scoped Topology

def radicalLevel (N b : ℕ) (p : ℕ → ℕ) (j : ℕ) := N * ∏ i ∈ range j, p (i+b)

@[simp] theorem radicalLevel_zero (N b : ℕ) (p : ℕ → ℕ) : radicalLevel N b p 0 = N := by
  simp [radicalLevel]

theorem radicalLevel_succ (N b : ℕ) (p : ℕ → ℕ) (j : ℕ) :
    radicalLevel N b p (j+1) = radicalLevel N b p j * p (j+b) := by
  simp [radicalLevel,prod_range_succ,Nat.mul_assoc]

theorem radicalLevel_pos {N : ℕ} (hn : 0<N) (b : ℕ) {p : ℕ → ℕ}
    (pos : ∀ j, 0<p j) (j : ℕ) : 0<radicalLevel N b p j := by
  induction j with
  | zero => simpa using hn
  | succ j ih => rw [radicalLevel_succ]; exact Nat.mul_pos ih (pos _)

theorem prime_not_dvd_radicalLevel {N : ℕ} (hn : 0<N) {p : ℕ → ℕ} (mono : StrictMono p)
    (prime : ∀ j, (p j).Prime) (j : ℕ) :
    ¬p (j+(2*N+1)) ∣ 2*radicalLevel N (2*N+1) p j := by
  let b := 2*N+1
  have index (i : ℕ) : i≤p i := mono.id_le i
  change ¬p (j+b) ∣ 2*(N * ∏ i ∈ range j, p (i+b))
  rw [← Nat.mul_assoc]
  intro dvd
  rcases (prime _).dvd_mul.mp dvd with bad | bad
  · have lo : 2*N < p (j+b) := (show 2*N < j+b by dsimp [b]; omega).trans_le (index _)
    exact lo.not_ge (Nat.le_of_dvd (by omega) bad)
  · obtain ⟨i,hi,di⟩ := (Prime.dvd_finsetProd_iff (prime _).prime _).mp bad
    have eqn := (Nat.prime_dvd_prime_iff_eq (prime _) (prime _)).mp di
    exact (mono (Nat.add_lt_add_right (mem_range.mp hi) b)).ne eqn.symm

theorem sparse_doubling_contradiction {N : ℕ} (hn : 0<N) (b : ℕ) {p : ℕ → ℕ}
    (mono : StrictMono p) (prime : ∀ j,(p j).Prime)
    (small : ∃ᶠ j in atTop, p j≤(j+1)^4) {C : ℝ} (hC : 0≤C)
    (both : ∀ j : ℕ, (2:ℝ)^j ≤ C*(1+Real.log (radicalLevel N b p j))) : False := by
  have shift : ∃ᶠ j in atTop, p (j+b) ≤ (j+b+1)^4 := by
    apply frequently_atTop.mpr
    intro j
    obtain ⟨t,ht,htp⟩ := frequently_atTop.mp small (j+b)
    exact ⟨t-b,by omega,by simpa only [Nat.sub_add_cancel (show b≤t by omega)] using htp⟩
  have bound (j : ℕ) (good : p (j+b)≤(j+b+1)^4) :
      (2:ℝ)^j ≤ C*(1+Real.log N+4*(j:ℝ)*(j+b+1)) := by
    have prod_bound : radicalLevel N b p j ≤ N * p (j+b)^j := by
      unfold radicalLevel
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∏ _i ∈ range j, p (j+b) := by
          apply Finset.prod_le_prod
          intro i hi
          exact mono.monotone (Nat.add_le_add_right (mem_range.mp hi).le b)
        _ = _ := by simp
    have pos := radicalLevel_pos hn b (fun t ↦ (prime t).pos) j
    have lg := Real.log_le_log (by exact_mod_cast pos : 0 < (radicalLevel N b p j : ℝ))
      (by exact_mod_cast prod_bound : (radicalLevel N b p j : ℝ) ≤ ((N * p (j+b)^j : ℕ):ℝ))
    have lp := Real.log_le_log (by exact_mod_cast (prime (j+b)).pos : 0<(p (j+b):ℝ))
      (by exact_mod_cast good : (p (j+b):ℝ) ≤ (((j+b+1)^4 : ℕ):ℝ))
    push_cast at lg lp
    rw [Real.log_pow] at lp
    rw [Real.log_mul (by positivity) (by exact_mod_cast pow_ne_zero j (prime (j+b)).ne_zero),Real.log_pow] at lg
    have logsmall := Real.log_le_sub_one_of_pos (by positivity : 0<(j:ℝ)+b+1)
    have lj : (0:ℝ)≤j := by positivity
    have z : 0 ≤ 4*((j:ℝ)+b+1)-Real.log (p (j+b)) := by norm_num at lp; linarith
    exact (both j).trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg lj z]) hC)
  have dec (m : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : 1 < (2:ℝ))
  have limit : Tendsto (fun j : ℕ ↦ C*(1+Real.log N+4*(j:ℝ)*(j+b+1))/2^j) atTop (𝓝 0) := by
    have h := (((dec 0).const_mul (C*(1+Real.log N))).add ((dec 1).const_mul (4*C*(b+1)))).add
      ((dec 2).const_mul (4*C))
    convert h using 1
    · ext j
      ring
    · simp
  obtain ⟨j,good,less⟩ := (shift.and_eventually (limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  exact (not_lt_of_ge ((le_div_iff₀ (by positivity : (0:ℝ)<2^j)).mpr (by simpa using bound j good))) less

end OggCES.CDT
