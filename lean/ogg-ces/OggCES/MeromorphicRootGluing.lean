import OggCES.MeromorphicRoots
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! # Gluing meromorphic roots on an exhaustion

Two meromorphic roots on a connected domain differ by a single root of
unity. Factoring the difference of powers and applying the identity theorem
proves this even where either function has zeros or poles.
-/

section
noncomputable section

namespace OggCES.J0

open Set Filter Function
open scoped Topology

private theorem eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE {U : Set ℂ} {f g : ℂ → ℂ} :
    f =ᶠ[codiscreteWithin U] g ↔ ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, y ∈ U → f y = g y := by
  simp [EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE,
    Set.union_def, imp_iff_not_or, or_comm]

private theorem meromorphicNFOn_const_smul_iff_meromorphicNFOn {U : Set ℂ} {f : ℂ → ℂ}
    {c : ℂ} (hc : c ≠ 0) : MeromorphicNFOn (c • f) U ↔ MeromorphicNFOn f U :=
  meromorphicNFOn_smul_iff_right_of_analyticOnNhd (g := fun _ ↦ c)
    analyticOnNhd_const (fun _ _ ↦ hc)

private theorem codiscrete_to_punctured {U : Set ℂ} (ho : IsOpen U) {x : ℂ} (hx : x ∈ U)
    {f g : ℂ → ℂ} (h : f =ᶠ[codiscreteWithin U] g) : f =ᶠ[𝓝[≠] x] g := by
  filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp h x hx,
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy hyU
  exact hy hyU

/-- Two meromorphic functions in normal form with equal n-th powers
on a connected open set differ there by an n-th root of unity. -/
theorem meromorphic_roots_eq_up_to_scalar {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    {r s : ℂ → ℂ} (hr : MeromorphicNFOn r U) (hs : MeromorphicNFOn s U)
    {n : ℕ} (hn : 0 < n) (he : r^n =ᶠ[codiscreteWithin U] s^n) :
    ∃ c : ℂ, c^n = 1 ∧ EqOn r (c • s) U := by
  classical
  obtain ⟨z,hz⟩ := hc.nonempty
  let A := Polynomial.nthRootsFinset n (1 : ℂ)
  let L (c : ℂ) : ℂ → ℂ := r - c • s
  have mer (c : ℂ) : MeromorphicOn (L c) U :=
    fun x hx ↦ (hr.meromorphicOn x hx).sub ((show MeromorphicAt (fun _ : ℂ ↦ c) x from analyticAt_const.meromorphicAt).smul (hs.meromorphicOn x hx))
  have factors : (∏ c ∈ A, L c) = r^n - s^n := by
    ext x
    simpa [A,L] using ((Complex.isPrimitiveRoot_exp n hn.ne').pow_sub_pow_eq_prod_sub_mul
      (r x) (s x) hn).symm
  have sum : (∑ c ∈ A, meromorphicOrderAt (L c) z) = ⊤ := by
    rw [← meromorphicOrderAt_prod (fun a _ ↦ mer a z hz),factors,meromorphicOrderAt_eq_top_iff]
    filter_upwards [codiscrete_to_punctured ho hz he] with x hx
    exact sub_eq_zero.mpr hx
  obtain ⟨c,hcA,hzord⟩ := WithTop.sum_eq_top.mp sum
  have hc1 := (Polynomial.mem_nthRootsFinset hn 1).mp hcA
  have cnz : c ≠ 0 := fun h ↦ by simp [h,zero_pow hn.ne'] at hc1
  have normal := (meromorphicNFOn_const_smul_iff_meromorphicNFOn cnz).mpr hs
  refine ⟨c,hc1,fun x hx ↦ ?_⟩
  have hxord : meromorphicOrderAt (L c) x = ⊤ := by
    by_contra h
    exact (mer c).meromorphicOrderAt_ne_top_of_isPreconnected hc.isPreconnected hx hz h hzord
  apply EventuallyEq.eq_of_nhds
  apply ((hr hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (normal hx)).mp
  exact (meromorphicOrderAt_eq_top_iff.mp hxord).mono fun _ h ↦ sub_eq_zero.mp h

/-- A chosen representative of a meromorphic root in normal form. -/
structure MeromorphicRoot (f : ℂ → ℂ) (n : ℕ) (U : Set ℂ) where
  val : ℂ → ℂ
  normal : MeromorphicNFOn val U
  power : val^n =ᶠ[codiscreteWithin U] f

namespace MeromorphicRoot

variable {f : ℂ → ℂ} {n : ℕ} {U V : Set ℂ}

/-- Put a root in normal form without affecting the represented germs. -/
def ofMeromorphic {r : ℂ → ℂ} (mer : MeromorphicOn r U) (h : r^n =ᶠ[codiscreteWithin U] f) :
    MeromorphicRoot f n U where
  val := toMeromorphicNFOn r U
  normal := meromorphicNFOn_toMeromorphicNFOn r U
  power := ((toMeromorphicNFOn_eqOn_codiscrete mer).symm.pow_const n).trans h

/-- A scalar multiple of a root remains a normalized root. -/
def scale (r : MeromorphicRoot f n U) (c : ℂ) (hc : c^n = 1) (hn : 0 < n) : MeromorphicRoot f n U where
  val := c • r.val
  normal := (meromorphicNFOn_const_smul_iff_meromorphicNFOn
    (show c ≠ 0 from fun e ↦ by simp [e,zero_pow hn.ne'] at hc)).mpr r.normal
  power := by
    filter_upwards [r.power] with x hx
    change (c*r.val x)^n = _
    rw [mul_pow,hc,one_mul]
    exact hx

theorem can_extend (r : MeromorphicRoot f n U) (s : MeromorphicRoot f n V) (sub : U ⊆ V)
    (ho : IsOpen U) (hc : IsConnected U) (hn : 0 < n) :
    ∃ t : MeromorphicRoot f n V, EqOn r.val t.val U := by
  obtain ⟨c,h1,h⟩ := meromorphic_roots_eq_up_to_scalar (s := s.val) ho hc r.normal (fun {_} hx ↦ s.normal (sub hx))
    hn (r.power.trans (s.power.filter_mono (codiscreteWithin_mono sub)).symm)
  exact ⟨s.scale c h1 hn,h⟩

/-- Extend roots over an increasing open covering. Equality of normalized
representatives on earlier domains makes the resulting function well defined. -/
theorem glue (W : ℕ → Set ℂ) (inc : Monotone W) (op : ∀ k, IsOpen (W k)) (con : ∀ k, IsConnected (W k))
    (hn : 0 < n) (roots : ∀ k, Nonempty (MeromorphicRoot f n (W k))) :
    Nonempty (MeromorphicRoot f n (⋃ k, W k)) := by
  classical
  let next (k : ℕ) (r : MeromorphicRoot f n (W k)) :=
    r.can_extend (roots (k+1)).some (inc (Nat.le_succ k)) (op k) (con k) hn
  let branch (k : ℕ) : MeromorphicRoot f n (W k) :=
    Nat.rec (motive := fun j ↦ MeromorphicRoot f n (W j)) (roots 0).some
      (fun j r ↦ (next j r).choose) k
  have step (k : ℕ) : EqOn (branch k).val (branch (k+1)).val (W k) := (next k (branch k)).choose_spec
  have agree {i j : ℕ} (h : i ≤ j) : EqOn (branch i).val (branch j).val (W i) := by
    intro x hx
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ih.trans (step j (inc hj hx))
  let R (x : ℂ) := if h : ∃ k, x ∈ W k then (branch h.choose).val x else 0
  have same (k : ℕ) : EqOn R (branch k).val (W k) := by
    intro x hx
    have ex : ∃ j, x ∈ W j := ⟨k,hx⟩
    rw [show R x = (branch ex.choose).val x from dif_pos ex]
    rcases le_total ex.choose k with h | h
    · exact agree h ex.choose_spec
    · exact (agree h hx).symm
  have localEq (k : ℕ) {x} (hx : x ∈ W k) : R =ᶠ[𝓝 x] (branch k).val :=
    Filter.mem_of_superset ((op k).mem_nhds hx) (same k)
  refine ⟨⟨R,?_,?_⟩⟩
  · intro x hx
    obtain ⟨k,hx⟩ := mem_iUnion.mp hx
    exact (meromorphicNFAt_congr (localEq k hx)).mpr ((branch k).normal hx)
  · apply eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
    intro x hx
    obtain ⟨k,hx⟩ := mem_iUnion.mp hx
    filter_upwards [(localEq k hx).filter_mono nhdsWithin_le_nhds,
      codiscrete_to_punctured (op k) hx (branch k).power] with y hy hp _
    change R y ^ n = _
    rw [hy]
    exact hp

end MeromorphicRoot

/-- Every nonzero meromorphic function on the upper half plane whose
orders are divisible by n has a global meromorphic n-th root. The divisor
can have infinitely many points accumulating at the real boundary or infinity.
The root is in normal form and its n-th power agrees as a meromorphic germ
at every point of the open half plane. -/
theorem exists_meromorphic_root_upperHalfPlane {f : ℂ → ℂ}
    (mer : MeromorphicOn f {z | 0 < z.im}) (nonzero : ∀ z : ℂ, 0 < z.im → meromorphicOrderAt f z ≠ ⊤)
    {n : ℕ} (hn : 0 < n) (divides : ∀ z : ℂ, 0 < z.im → (n : ℤ) ∣ (meromorphicOrderAt f z).untop₀) :
    ∃ R : ℂ → ℂ, MeromorphicNFOn R {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → R^n =ᶠ[𝓝[≠] z] f := by
  let a (k : ℕ) : ℝ := k+2
  have pos (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have gt (k : ℕ) : 1 < a k := by dsimp [a]; linarith
  have am : Monotone a := fun _ _ h ↦ by dsimp [a]; exact_mod_cast Nat.add_le_add_right h 2
  let W (k : ℕ) := Metric.ball (0 : ℂ) (a k) ∩ {z : ℂ | (a k)⁻¹ < z.im}
  let K (k : ℕ) := Metric.closedBall (0 : ℂ) (a k) ∩ {z : ℂ | (a k)⁻¹ ≤ z.im}
  have wk (k : ℕ) : W k ⊆ K k := fun z hx ↦ ⟨Metric.ball_subset_closedBall hx.1,(show (a k)⁻¹ < z.im from hx.2).le⟩
  have ku (k : ℕ) : K k ⊆ {z : ℂ | 0 < z.im} := fun _ hx ↦ (inv_pos.mpr (pos k)).trans_le (show _ ≤ _ from hx.2)
  have sub (k : ℕ) : W k ⊆ {z : ℂ | 0 < z.im} := (wk k).trans (ku k)
  have op (k : ℕ) : IsOpen (W k) := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have ne (k : ℕ) : (W k).Nonempty := by
    refine ⟨Complex.I,?_,?_⟩
    · simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_I] using gt k
    · simpa only [mem_ofPred_eq,Complex.I_im] using (inv_lt_one_of_one_lt₀ (gt k))
  have sc (k : ℕ) : IsSimplyConnected (W k) := by
    have : ContractibleSpace (W k) := ((convex_ball (0 : ℂ) (a k)).inter
      (convex_halfSpace_im_gt _)).contractibleSpace (ne k)
    exact inferInstanceAs (SimplyConnectedSpace _)
  have inc : Monotone W := by
    intro i j hij z hz
    exact ⟨Metric.ball_subset_ball (am hij) hz.1, (inv_anti₀ (pos i) (am hij)).trans_lt hz.2⟩
  have cover : (⋃ k, W k) = {z : ℂ | 0 < z.im} := by
    apply Subset.antisymm (iUnion_subset sub)
    intro z (hz : 0 < z.im)
    obtain ⟨k,hk⟩ := exists_nat_gt (max ‖z‖ z.im⁻¹)
    have h : max ‖z‖ z.im⁻¹ < a k := hk.trans (by dsimp [a]; linarith)
    exact mem_iUnion.mpr ⟨k,by simpa only [Metric.mem_ball,dist_zero_right] using (le_max_left ..).trans_lt h,
      (inv_lt_comm₀ (pos k) hz).mpr ((le_max_right ..).trans_lt h)⟩
  have roots (k : ℕ) : Nonempty (MeromorphicRoot f n (W k)) := by
    have compact : IsCompact (K k) := (isCompact_closedBall (0 : ℂ) _).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
    have merW : MeromorphicOn f (W k) := fun z hz ↦ mer z (sub k hz)
    have merK : MeromorphicOn f (K k) := fun z hz ↦ mer z (ku k hz)
    obtain ⟨r,hr,eqn⟩ := exists_meromorphic_root_of_finite_divisor (sc k) (op k) merW
      (fun z ↦ nonzero _ (sub k z.property)) (merK.divisor_support_finite_of_subset compact (wk k)) hn
      (fun z hz ↦ by rw [MeromorphicOn.divisor_apply merW hz]; exact divides z (sub k hz))
    exact ⟨MeromorphicRoot.ofMeromorphic hr eqn⟩
  obtain ⟨r⟩ := MeromorphicRoot.glue W inc op (fun k ↦ (sc k).isPathConnected.isConnected) hn roots
  refine ⟨r.val,cover ▸ r.normal,fun z hz ↦ ?_⟩
  exact codiscrete_to_punctured (isOpen_iUnion op) (cover.symm ▸ hz) r.power

end OggCES.J0
