module

public import OggCES.WeakOrbitDescent
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Positive complex convergence radii of formal solutions of a
polynomial fixed-point equation with a factor of the uniformizer. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ArchConvergence
open Polynomial
open scoped PowerSeries

abbrev Series := PowerSeries ℂ

def weight (x : Series) (r : ℝ) (i : ℕ) := ‖x.coeff i‖ * r^i

def partialNorm (x : Series) (r : ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, weight x r i

theorem weight_nonneg (x : Series) {r : ℝ} (hr : 0 ≤ r) (i) : 0 ≤ weight x r i :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

theorem partial_nonneg (x : Series) {r : ℝ} (hr : 0 ≤ r) (N) : 0 ≤ partialNorm x r N :=
  Finset.sum_nonneg fun i _ ↦ weight_nonneg x hr i

theorem partial_mono (x : Series) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) (N) :
    partialNorm x r N ≤ partialNorm x s N := Finset.sum_le_sum fun i _ ↦
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs i) (norm_nonneg _)

theorem partial_add (x y : Series) {r : ℝ} (hr : 0 ≤ r) (N) :
    partialNorm (x+y) r N ≤ partialNorm x r N + partialNorm y r N := by
  simp only [partialNorm,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [weight,map_add,add_mul] using
    mul_le_mul_of_nonneg_right (norm_add_le (x.coeff i) (y.coeff i)) (pow_nonneg hr i)

theorem partial_mul (x y : Series) {r : ℝ} (hr : 0 ≤ r) (N) :
    partialNorm (x*y) r N ≤ partialNorm x r N * partialNorm y r N := by
  classical
  let d := Finset.HasAntidiagonal.antidiagonal (A := ℕ)
  let f (p : ℕ × ℕ) := weight x r p.1 * weight y r p.2
  have term (i : ℕ) : weight (x*y) r i ≤ ∑ p ∈ d i, f p := by
    rw [weight,PowerSeries.coeff_mul]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr i)).trans_eq
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp,pow_add,norm_mul]
    dsimp [f,weight]
    ring
  apply (Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦ term i).trans
  rw [← Finset.sum_biUnion,partialNorm,partialNorm,Finset.sum_mul]
  · simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hp
      have e := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      simp only [Finset.mem_product,Finset.mem_range] at hi ⊢
      omega
    · intro p _ _
      exact mul_nonneg (weight_nonneg x hr _) (weight_nonneg y hr _)
  · intro i _ j _ ne
    change Disjoint (d i) (d j)
    rw [Finset.disjoint_left]
    exact fun p hi hj ↦ ne ((Finset.HasAntidiagonal.mem_antidiagonal.mp hi).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hj))

theorem partial_C (c : ℂ) {r : ℝ} (_hr : 0 ≤ r) (N) : partialNorm (PowerSeries.C c) r N ≤ ‖c‖ := by
  cases N with
  | zero => simp [partialNorm]
  | succ N =>
    rw [partialNorm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp [weight]
    · intro i _ ne
      simp [weight, PowerSeries.coeff_C, ne]

theorem partial_X_mul (x : Series) (r : ℝ) (N) :
    partialNorm (PowerSeries.X*x) r (N+1) = r * partialNorm x r N := by
  rw [partialNorm,Finset.sum_range_succ',partialNorm,Finset.mul_sum]
  simp only [weight, PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,PowerSeries.constantCoeff_X,
    zero_mul,norm_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm PowerSeries.X x,PowerSeries.coeff_succ_mul_X,pow_succ]
  ring

theorem partial_pow (x : Series) {r : ℝ} (hr : 0 ≤ r) (n N : ℕ) :
    partialNorm (x^n) r N ≤ (partialNorm x r N)^n := by
  induction n with
  | zero => simpa only [pow_zero, norm_one, map_one] using partial_C 1 hr N
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (partial_mul _ _ hr _).trans (mul_le_mul_of_nonneg_right ih (partial_nonneg x hr N))

theorem partial_finsetSum {I : Type*} (s : Finset I) (x : I → Series) {r : ℝ} (hr : 0 ≤ r) (N) :
    partialNorm (∑ i ∈ s, x i) r N ≤ ∑ i ∈ s, partialNorm (x i) r N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialNorm,weight]
  | insert a s ne ih =>
    simp only [Finset.sum_insert ne]
    exact (partial_add _ _ hr _).trans (add_le_add_right ih _)

/-- An ordinary positive convergence radius, expressed using absolute sums. -/
def Converges (x : Series) := ∃ r : ℝ, 0 < r ∧ Summable (weight x r)

private theorem fixed_point_at_radius (P : Series[X]) (c : ℂ) {u : Series}
    (eqn : u = PowerSeries.C c + PowerSeries.X * P.eval u) {R : ℝ} (hR : 0 < R)
    (bound : ∀ i, Summable (weight (P.coeff i) R)) : Converges u := by
  let B := ‖c‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let L := ∑ i ∈ Finset.range (P.natDegree+1), (∑' n,weight (P.coeff i) R n) * B^i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ mul_nonneg (tsum_nonneg (weight_nonneg _ hR.le)) (pow_nonneg hB.le _)
  let r := min R (L+1)⁻¹
  have hr : 0 < r := lt_min hR (inv_pos.mpr (by positivity))
  have rR : r ≤ R := min_le_left _ _
  have small : r * L ≤ 1 := by
    calc r * L ≤ r * (L+1) := by gcongr; linarith
         _ ≤ (L+1)⁻¹ * (L+1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
         _ = 1 := inv_mul_cancel₀ (by positivity)
  have upper (N : ℕ) : partialNorm u r N ≤ B := by
    induction N with
    | zero => simpa only [partialNorm,Finset.range_zero,Finset.sum_empty] using hB.le
    | succ n ih =>
      have hval : partialNorm (P.eval u) r n ≤ L := by
        rw [Polynomial.eval_eq_sum_range]
        apply (partial_finsetSum _ _ hr.le _).trans
        apply Finset.sum_le_sum
        intro i _
        apply (partial_mul _ _ hr.le _).trans
        apply mul_le_mul _ _ (partial_nonneg _ hr.le n) (tsum_nonneg (weight_nonneg _ hR.le))
        · exact (partial_mono _ hr.le rR n).trans ((bound i).sum_le_tsum _ (fun j _ ↦ weight_nonneg _ hR.le j))
        · exact (partial_pow u hr.le _ _).trans (pow_le_pow_left₀ (partial_nonneg _ hr.le _) ih i)
      conv_lhs => rw [eqn]
      apply (partial_add _ _ hr.le _).trans
      rw [partial_X_mul]
      exact (add_le_add (partial_C c hr.le _) (mul_le_mul_of_nonneg_left hval hr.le)).trans (add_le_add_right small _)
  exact ⟨r,hr,summable_of_sum_range_le (weight_nonneg u hr.le) upper⟩

theorem summable_smaller {x : Series} {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s)
    (summ : Summable (weight x s)) : Summable (weight x r) :=
  summ.of_nonneg_of_le (weight_nonneg x hr) (fun _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs _) (norm_nonneg _))

private theorem common {x y : Series} (hx : Converges x) (hy : Converges y) :
    ∃ r : ℝ, 0 < r ∧ Summable (weight x r) ∧ Summable (weight y r) := by
  obtain ⟨r,pos,rx⟩ := hx
  obtain ⟨s,pos',sy⟩ := hy
  have h := lt_min pos pos'
  exact ⟨_,h,summable_smaller h.le (min_le_left _ _) rx,summable_smaller h.le (min_le_right _ _) sy⟩

theorem converges_C (c : ℂ) : Converges (PowerSeries.C c) := ⟨1,one_pos,
  summable_of_sum_range_le (weight_nonneg _ zero_le_one) (partial_C c zero_le_one)⟩

def convergentRing : Subring Series where
  carrier := {x | Converges x}
  zero_mem' := by simpa using converges_C 0
  one_mem' := by simpa using converges_C 1
  add_mem' {x y} hx hy := by
    obtain ⟨r,hr,sx,sy⟩ := common hx hy
    refine ⟨r,hr,summable_of_sum_range_le (c := (∑' n,weight x r n) + (∑' n,weight y r n)) (weight_nonneg _ hr.le) fun n ↦ (partial_add x y hr.le n).trans ?_⟩
    exact add_le_add (sx.sum_le_tsum _ (fun _ _ ↦ weight_nonneg x hr.le _))
      (sy.sum_le_tsum _ (fun _ _ ↦ weight_nonneg y hr.le _))
  mul_mem' {x y} hx hy := by
    obtain ⟨r,hr,sx,sy⟩ := common hx hy
    refine ⟨r,hr,summable_of_sum_range_le (c := (∑' n,weight x r n) * (∑' n,weight y r n)) (weight_nonneg _ hr.le) fun n ↦ (partial_mul x y hr.le n).trans ?_⟩
    exact mul_le_mul (sx.sum_le_tsum _ (fun _ _ ↦ weight_nonneg x hr.le _))
      (sy.sum_le_tsum _ (fun _ _ ↦ weight_nonneg y hr.le _)) (partial_nonneg _ hr.le n) (tsum_nonneg (weight_nonneg x hr.le))
  neg_mem' {x} hx := by
    obtain ⟨r,hr,s⟩ := hx
    exact ⟨r,hr,s.congr fun n ↦ by simp [weight]⟩

private theorem common_finset (p : Series[X]) (mem : ∀ i, Converges (p.coeff i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, Summable (weight (p.coeff i) r) := by
  classical
  choose r pos summ using mem
  let s := Finset.range (p.natDegree+1)
  have ne : s.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let R := s.inf' ne r
  have hR : 0 < R := (Finset.lt_inf'_iff ne).mpr fun i _ ↦ pos i
  refine ⟨R,hR,fun i ↦ ?_⟩
  by_cases hi : i ∈ s
  · exact summable_smaller hR.le (Finset.inf'_le _ hi) (summ i)
  · have lt : p.natDegree < i := by simp [s] at hi; omega
    rw [coeff_eq_zero_of_natDegree_lt lt]
    exact (summable_zero (α := ℝ) (β := ℕ)).congr fun n ↦ by simp [weight]

theorem fixed_point (p : convergentRing[X]) (c : ℂ) {u : Series}
    (eqn : u = PowerSeries.C c + PowerSeries.X * p.eval₂ convergentRing.subtype u) :
    Converges u := by
  let P := p.map convergentRing.subtype
  obtain ⟨r,hr,b⟩ := common_finset P (fun i ↦ by simpa only [P,coeff_map,Subring.subtype_apply] using! (p.coeff i).property)
  apply fixed_point_at_radius P c _ hr b
  simpa only [P,Polynomial.eval_map] using eqn

def tail (k : ℕ) (u : Series) : Series := PowerSeries.mk fun n ↦ u.coeff (n+k)

theorem tail_mul (k : ℕ) (x : Series) : tail k (PowerSeries.X^k * x) = x := by
  ext n
  simp [tail,PowerSeries.coeff_X_pow_mul]

theorem tail_converges (k : ℕ) {x : Series} (h : Converges x) : Converges (tail k x) := by
  obtain ⟨r,hr,s⟩ := h
  have sum := (summable_nat_add_iff k).mpr s
  refine ⟨r,hr,(sum.mul_right (r^k)⁻¹).congr fun i ↦ ?_⟩
  simp [tail,weight,pow_add,mul_assoc,hr.ne']

theorem decomposition (k : ℕ) (x : Series) :
    ((PowerSeries.trunc k x : ℂ[X]) : Series) + PowerSeries.X^k * tail k x = x := by
  ext n
  rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,PowerSeries.coeff_X_pow_mul']
  by_cases h : n < k
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h,tail]

theorem decompose_one (u : Series) :
    PowerSeries.C (PowerSeries.constantCoeff u) + PowerSeries.X * tail 1 u = u := by
  simpa [PowerSeries.trunc_one] using decomposition 1 u

theorem converges_polynomial (P : ℂ[X]) : Converges (P : Series) := by
  refine ⟨1,one_pos,summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun n hn ↦ ?_⟩
  have lt : P.natDegree < n := by simp at hn; omega
  simp [weight,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt lt]

private def parameter : convergentRing := ⟨PowerSeries.X,by change Converges PowerSeries.X; simpa using converges_polynomial (X : ℂ[X])⟩

private def scalar (c : ℂ) : convergentRing := ⟨PowerSeries.C c,converges_C c⟩

private def shift (k : ℕ) (a : convergentRing) : convergentRing := ⟨tail k a.val,tail_converges k a.property⟩

private theorem regular_linear {v : Series} (a b : convergentRing) (H : convergentRing[X])
    (nb : PowerSeries.constantCoeff b.val ≠ 0)
    (ev : a.val + b.val*v + PowerSeries.X * H.eval₂ convergentRing.subtype v = 0) : Converges v := by
  let a₀ := PowerSeries.constantCoeff a.val
  let b₀ := PowerSeries.constantCoeff b.val
  let c := (-b₀⁻¹)
  let P := C (scalar c) * (C (shift 1 a) + C (shift 1 b)*X + H)
  apply fixed_point P (c*a₀)
  have eq := ev
  rw [← decompose_one a.val,← decompose_one b.val] at eq
  simp only [P,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,Subring.subtype_apply,scalar,shift,map_mul]
  have cb : PowerSeries.C c * PowerSeries.C b₀ = -(1:Series) := by
    rw [← map_mul,show c*b₀ = -1 by simp [c,b₀,nb],map_neg,map_one]
  linear_combination -PowerSeries.C c * eq + v*cb

/-- In one variable each formal algebraic branch over convergent complex series
converges, including at an arbitrary multiple root of the special fibre. -/
theorem algebraic_converges {u : Series} (P : convergentRing[X]) (np : P ≠ 0)
    (ev : P.eval₂ convergentRing.subtype u = 0) : Converges u := by
  classical
  generalize deg : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    have positive : P.natDegree ≠ 0 := by
      intro z
      have e := eq_C_of_natDegree_eq_zero z
      rw [e,eval₂_C] at ev
      exact np (e.trans (by rw [show P.coeff 0 = 0 from Subtype.ext ev,C_0]))
    by_cases dz : P.derivative.eval₂ convergentRing.subtype u = 0
    · have nd : P.derivative ≠ 0 := by
        intro z
        have h := congrArg (fun T : convergentRing[X] ↦ T.coeff (P.natDegree-1)) z
        rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero positive),coeff_natDegree,coeff_zero] at h
        have ne : ((P.natDegree - 1 : ℕ) : convergentRing) + 1 ≠ 0 := by
          intro zero
          let val := PowerSeries.constantCoeff.comp convergentRing.subtype
          have cast := congrArg val zero
          simp only [map_add,map_natCast,map_one,map_zero] at cast
          exact_mod_cast (show ¬(P.natDegree - 1 + 1 = 0) from Nat.succ_ne_zero _) (by exact_mod_cast cast)
        exact (mul_ne_zero (leadingCoeff_ne_zero.mpr np) ne) h
      exact ih _ (deg ▸ natDegree_derivative_lt positive) P.derivative nd dz rfl
    let D := P.derivative.eval₂ convergentRing.subtype u
    let d := D.order.toNat
    let m := d+1
    let t : convergentRing := ⟨(PowerSeries.trunc m u : ℂ[X]),converges_polynomial _⟩
    let v := tail m u
    let ξ := (PowerSeries.X : Series)
    have rep : t.val + ξ^m*v = u := decomposition m u
    let Q := taylor t P
    let a := Q.coeff 0
    let b := Q.coeff 1
    let H := Q.divX.divX
    let L := H.comp (C (parameter^m) * X)
    let E := L.eval₂ convergentRing.subtype v
    have evalQ : Q.eval₂ convergentRing.subtype (ξ^m*v) = 0 := by
      rw [show Q = P.comp (X + C t) from rfl,Polynomial.eval₂_comp]
      simpa only [eval₂_add,eval₂_C,eval₂_X,Subring.subtype_apply,add_comm (ξ^m*v),rep] using ev
    have identity (x : Series) : Q.eval₂ convergentRing.subtype x =
        a.val + b.val*x + x^2*H.eval₂ convergentRing.subtype x := by
      have e := congrArg (Polynomial.eval₂ convergentRing.subtype x) (divX_mul_X_add Q)
      have e' := congrArg (Polynomial.eval₂ convergentRing.subtype x) (divX_mul_X_add Q.divX)
      simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_C, coeff_divX,zero_add,Subring.subtype_apply] at e e'
      dsimp [a,b,H]
      linear_combination -e - x*e'
    have eq : a.val + b.val*(ξ^m*v) + (ξ^m*v)^2*E = 0 := by
      have e : E = H.eval₂ convergentRing.subtype (ξ^m*v) := by simp [E,L,eval₂_comp,parameter,ξ]
      rw [e,← identity,evalQ]
    have db : ξ^m ∣ D-b.val := by
      have e : b.val = (P.derivative.map convergentRing.subtype).eval t.val := by
        change convergentRing.subtype (Q.coeff 1) = _
        rw [show Q.coeff 1 = P.derivative.eval t from taylor_coeff_one ..,← Polynomial.eval_map_apply]
        rfl
      rw [e,show D = (P.derivative.map convergentRing.subtype).eval u from (Polynomial.eval_map ..).symm]
      apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ _)
      exact ⟨v,sub_eq_iff_eq_add.mpr ((add_comm _ _).trans rep).symm⟩
    obtain ⟨s,ds⟩ := db
    have bform : b.val = ξ^d*(D.divXPowOrder - ξ*s) := by
      have de : ξ^d * D.divXPowOrder = D := PowerSeries.X_pow_order_mul_divXPowOrder
      dsimp [m] at ds
      rw [pow_succ] at ds
      linear_combination -ds - de
    let B := shift d b
    have Bform : B.val = D.divXPowOrder - ξ*s := by
      change tail d b.val = _
      rw [bform,tail_mul]
    have Bmul : b.val = ξ^d*B.val := by rw [Bform,bform]
    have nb : PowerSeries.constantCoeff B.val ≠ 0 := by
      rw [Bform]
      simpa [ξ] using (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr dz)
    let W := v^2*E
    have fact : a.val = ξ^(m+d)*(-(B.val*v + ξ*W)) := by
      dsimp [W,m] at eq ⊢
      rw [Bmul] at eq
      simp only [pow_add,pow_succ] at eq ⊢
      linear_combination eq
    let A := shift (m+d) a
    have zero : A.val + B.val*v + ξ*W = 0 := by
      change tail (m+d) a.val + _ + _ = _
      rw [fact,tail_mul]
      ring
    have cv : Converges v := regular_linear A B (X^2*L) nb (by simpa [W,E,eval₂_pow] using zero)
    rw [← rep]
    exact convergentRing.add_mem t.property (convergentRing.mul_mem (convergentRing.pow_mem parameter.property _) cv)


open UpperHalfPlane Function Filter TraceCongruence WeakOrbit
open scoped MatrixGroups Manifold Topology

/-- The Taylor series of a genuine holomorphic germ has a positive
absolute convergence radius. -/
theorem converges_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : Converges (taylorAtZero f) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let s := r/2
  have hs : 0 < s := half_pos hr
  have mem : (s:ℂ) ∈ Metric.ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact half_lt_self hr
  have diff : DifferentiableOn ℂ f (Metric.ball 0 r) := fun q hq ↦ (hball hq).differentiableAt.differentiableWithinAt
  have expan : HasSum (fun n : ℕ ↦ (taylorAtZero f).coeff n * (s:ℂ)^n) (f s) := by
    apply (Complex.hasSum_taylorSeries_on_ball diff mem).congr_fun
    intro n
    simp only [sub_zero,smul_eq_mul,taylorAtZero,PowerSeries.coeff_mk,one_div]
    ring
  let _ : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  exact ⟨s,hs,expan.summable.norm.congr fun n ↦ by simp [weight,abs_of_pos hs]⟩

/-- Fractions of absolutely convergent germs are formal Laurent series. -/
def toLaurent : FractionRing convergentRing →+* LaurentSeries ℂ :=
  IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ ℂ).comp convergentRing.subtype)
    (HahnSeries.ofPowerSeries_injective.comp Subtype.val_injective)

private theorem toLaurent_apply (x : convergentRing) :
    toLaurent (algebraMap convergentRing _ x) = HahnSeries.ofPowerSeries ℤ ℂ x.val :=
  IsFractionRing.lift_algebraMap _ _

theorem common_denominator_branch {u : Series} (P : (FractionRing convergentRing)[X]) (np : P ≠ 0)
    (ev : P.eval₂ toLaurent (u : LaurentSeries ℂ) = 0) : Converges u := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors convergentRing) P
  have nq : Q ≠ 0 := fun e ↦ np (IsFractionRing.integerNormalization_eq_zero_iff.mp e)
  apply algebraic_converges Q nq
  have eq := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors convergentRing) toLaurent P ev
  have comp : toLaurent.comp (algebraMap convergentRing _) = (HahnSeries.ofPowerSeries ℤ ℂ).comp convergentRing.subtype :=
    RingHom.ext toLaurent_apply
  rw [comp,← Polynomial.hom_eval₂] at eq
  exact HahnSeries.ofPowerSeries_injective (eq.trans (map_zero _).symm)

private def constants : ℂ →+* convergentRing := PowerSeries.C.codRestrict _ converges_C

/-- Every complex power series satisfying a monic polynomial over ℂ[j]
in the actual width-h Fourier parameter converges near that cusp. -/
theorem j_equation_converges {h : ℕ} (hh : 0 < h) (P : ℂ[X][X]) (mon : P.Monic)
    {u : Series} (ev : LaurentDescent.eval₂vars (jAtWidth ℂ h hh) (u : LaurentSeries ℂ) P = 0) :
    Converges u := by
  let U := PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.expand h hh.ne' JFourier.unitSeries)
  have hol : AnalyticAt ℂ (fun q : ℂ ↦ analyticJUnit (q^h)) 0 := by
    have h0 : AnalyticAt ℂ analyticJUnit ((0:ℂ)^h) := by simpa [zero_pow hh.ne'] using analyticJUnit_analytic
    exact h0.comp (f := fun q : ℂ ↦ q^h) (analyticAt_id.pow h)
  have conv : Converges U := by
    rw [show U = _ from (JFourier.taylor_dilatedJUnit h hh.ne').symm]
    exact converges_taylor hol
  let t := algebraMap convergentRing (FractionRing convergentRing)
  let j := t ⟨U,conv⟩ / (t parameter)^h
  have lj : toLaurent j = jAtWidth ℂ h hh := by
    simp only [j,t,map_div₀,map_pow,toLaurent_apply,jAtWidth,JFourier.asLaurent_dilated,parameter,U]
  let e := eval₂RingHom (t.comp constants) j
  have comm : toLaurent.comp e = eval₂RingHom HahnSeries.C (jAtWidth ℂ h hh) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [e,RingHom.comp_apply,coe_eval₂RingHom,eval₂_C,t,toLaurent_apply]
      exact HahnSeries.ofPowerSeries_C _
    · simpa only [e,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X] using lj
  apply common_denominator_branch (P.map e) (mon.map e).ne_zero
  rwa [eval₂_map,comm]

/-- Positive convergence radius of *every* coefficient embedding of the
given finite-index weak modular function, without normality or simplicity
assumptions on the coefficient field or its Fourier branch. -/
theorem all_embeddings_positive_radius {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ)
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g)
    {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) {h : ℕ} (hh : 0 < h)
    (a : ℕ → K) (coeff : Expansion h (ι ∘ a) f) (σ : K →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : ℂ, ‖q‖ ≤ r → Summable (fun n : ℕ ↦ σ (a n) * q^n) := by
  obtain ⟨P,mon,_,_,rel⟩ := equation_all_embeddings ι hw hf hh a coeff
  obtain ⟨r,hr,s⟩ := j_equation_converges hh (P.map (mapRingHom σ)) (mon.map _)
      (u := PowerSeries.mk (σ ∘ a)) (rel ℂ σ)
  refine ⟨r,hr,fun q hq ↦ Summable.of_norm ?_⟩
  exact (summable_smaller (norm_nonneg q) hq s).congr fun n ↦ by simp [weight]

end OggCES.J0.ArchConvergence
