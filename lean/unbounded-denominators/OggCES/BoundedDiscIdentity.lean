module

public import OggCES.TateJDisk
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! A bounded nonarchimedean power series is determined by its punctured
germ about *any* point of the open unit disk. The binomial expansion about
a point inside the disk still represents the function on the entire disk. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.BoundedDisc

open Filter
open scoped Topology

variable {L : Type*} [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]

def value (a : ℕ → L) (q : L) := ∑' n, a n * q^n

private def term (a : ℕ → L) (b : L) (k j : ℕ) :=
  a (k+j) * (((k+j).choose k : ℕ) : L) * b^j

private def shifted (a : ℕ → L) (b : L) (k : ℕ) := ∑' j, term a b k j

omit [CompleteSpace L] in
private theorem term_le (a : ℕ → L) {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B) (b : L) (k j : ℕ) :
    ‖term a b k j‖ ≤ B * ‖b‖^j := by
  simp only [term,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one L _)).trans (ha _))
    (by positivity)

omit [IsUltrametricDist L] in
private theorem scalar_summable (a : ℕ → L) {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    {q : L} (hq : ‖q‖ < 1) : Summable (fun n ↦ a n * q^n) := by
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B) fun n ↦ by
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (ha _) (by positivity)

omit [CompleteSpace L] in
private theorem shift_bound (a : ℕ → L) {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    {b : L} (hb : ‖b‖ < 1) (k : ℕ) : ‖shifted a b k‖ ≤ B := by
  have B0 := (norm_nonneg _).trans (ha 0)
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro j
  exact (term_le a ha b k j).trans (mul_le_of_le_one_right B0 (pow_le_one₀ (norm_nonneg b) hb.le))

omit [CompleteSpace L] [IsUltrametricDist L] in
private theorem sum_diagonal (a : ℕ → L) (b h : L) (n : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, term a b kl.1 kl.2 * h^kl.1 = a n * (b+h)^n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ term a b k j * h^k) n,
    add_comm b h,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have e : k + (n-k) = n := by have := Finset.mem_range.mp hk; omega
  simp only [term,e]
  ring

private theorem translated_sum (a : ℕ → L) {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    {b h : L} (hb : ‖b‖ < 1) (hh : ‖h‖ < 1) :
    HasSum (fun k ↦ shifted a b k * h^k) (value a (b+h)) := by
  let f (kj : ℕ × ℕ) := term a b kj.1 kj.2 * h^kj.1
  have B0 := (norm_nonneg _).trans (ha 0)
  have su : Summable f := by
    have h1 := (summable_geometric_of_lt_one (norm_nonneg h) hh).mul_left B
    have h2 := summable_geometric_of_lt_one (norm_nonneg b) hb
    apply Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun i ↦ by positivity) (fun i ↦ by positivity))
    intro z
    change ‖term a b z.1 z.2 * h^z.1‖ ≤ (B * ‖h‖^z.1) * ‖b‖^z.2
    rw [norm_mul,norm_pow,mul_right_comm B]
    exact mul_le_mul_of_nonneg_right (term_le a ha b _ _) (by positivity)
  let E := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have diagonal : ∑' z, f z = value a (b+h) := by
    rw [← E.tsum_eq f]
    have s := (E.summable_iff.mpr su).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
    apply s.trans
    apply tsum_congr
    intro n
    rw [tsum_fintype]
    change ∑ t : Finset.HasAntidiagonal.antidiagonal n, f t.val = _
    exact ((Finset.HasAntidiagonal.antidiagonal n).sum_attach f).trans (sum_diagonal a b h n)
  have row (k : ℕ) : HasSum (fun j ↦ f (k,j)) (shifted a b k * h^k) := by
    have s : Summable (term a b k) := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left B) (term_le a ha b k)
    exact s.hasSum.mul_right _
  exact diagonal ▸ su.hasSum.prod_fiberwise row

omit [CompleteSpace L] [IsUltrametricDist L] in
private theorem hasSeries (a : ℕ → L) {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B) (b : L)
    (f : L → L) (eqn : ∀ h : L, ‖h‖ < 1 → HasSum (fun n ↦ a n * h^n) (f (b+h))) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars L a) b 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    apply Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (by positivity)) _
      ((summable_geometric_of_lt_one r.coe_nonneg (by simpa using hr)).mul_left B)
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact mul_le_mul_of_nonneg_right (ha _) (by positivity)
  · simp
  · intro h hh
    rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hh
    simpa [mul_comm] using eqn h hh

/-- Uniqueness on a punctured germ holds at every center in the disk,
including centers whose norm is arbitrarily close to one. -/
theorem coeff_zero_of_germ {a : ℕ → L} {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    {b : L} (hb : ‖b‖ < 1) (germ : value a =ᶠ[𝓝[≠] b] 0) : ∀ n, a n = 0 := by
  let f := value a
  have H := hasSeries (shifted a b) (shift_bound a ha hb) b f (fun _ ↦ translated_sum a ha hb)
  have hzero : f =ᶠ[𝓝 b] 0 :=
    (H.hasFPowerSeriesAt.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp germ
  have hz := H.hasFPowerSeriesAt.eq_zero_of_eventually hzero
  have allzero (z : L) (hz' : ‖z‖ < 1) : f z = 0 := by
    have hy : ‖z-b‖ < 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max z (-b)).trans_lt (max_lt hz' (by simpa using hb))
    have hs := H.hasSum (y := z-b) (by simpa [← ENNReal.coe_one, Metric.eball_coe, mem_ball_zero_iff] using hy)
    rw [hz] at hs
    simpa [add_sub_cancel] using hs.tsum_eq.symm
  have H0 := hasSeries a ha (0:L) f (fun y hy ↦ by simpa [f,value] using (scalar_summable a ha hy).hasSum)
  have ev : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:L) zero_lt_one] with z hz'
    exact allzero z (mem_ball_zero_iff.mp hz')
  have h := H0.hasFPowerSeriesAt.eq_zero_of_eventually ev
  intro n
  have hc := congrArg (fun s : FormalMultilinearSeries L L L ↦ s.coeff n) h
  simpa only [FormalMultilinearSeries.coeff_ofScalars, show (0 : FormalMultilinearSeries L L L).coeff n = 0 from rfl] using hc

/-- Finite scalar combinations of integer series have precisely the same
relations in every punctured disk germ as in their formal coefficient vectors. -/
theorem linear_combination_zero_iff {ι : Type*} [Fintype ι] (A : ι → PowerSeries ℤ)
    (c : ι → L) {β : L} (hb : ‖β‖ < 1) :
    ((fun q ↦ ∑ i, c i * TateJ.value (A i) q) =ᶠ[𝓝[≠] β] 0) ↔
      ∀ n, ∑ i, c i * (((A i).coeff n : ℤ) : L) = 0 := by
  let a (n : ℕ) := ∑ i, c i * (((A i).coeff n : ℤ) : L)
  have bound (n : ℕ) : ‖a n‖ ≤ ∑ i, ‖c i‖ := by
    apply norm_sum_le_of_le
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one L _)
  have eqn (q : L) (hq : ‖q‖ < 1) : value a q = ∑ i, c i * TateJ.value (A i) q := by
    have s (i : ι) := (scalar_summable (fun n ↦ (((A i).coeff n : ℤ) : L))
      (fun n ↦ IsUltrametricDist.norm_intCast_le_one L _) hq).hasSum.mul_left (c i)
    have u := hasSum_sum (s := Finset.univ) (fun i _ ↦ s i)
    simpa [a,value,TateJ.value,Finset.sum_mul,mul_assoc] using u.tsum_eq
  have small : ∀ᶠ q in 𝓝[≠] β, ‖q‖ < 1 := mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hb)
  have eqg : value a =ᶠ[𝓝[≠] β] (fun q ↦ ∑ i, c i * TateJ.value (A i) q) := small.mono eqn
  constructor
  · intro h
    exact coeff_zero_of_germ bound hb (eqg.trans h)
  · intro h
    have z : a = 0 := funext h
    filter_upwards [eqg] with q e
    simpa [z,value] using e.symm

end OggCES.J0.BoundedDisc
