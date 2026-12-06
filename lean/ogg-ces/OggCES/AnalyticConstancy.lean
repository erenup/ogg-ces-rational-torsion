import OggCES.CuspDegree
import Mathlib.NumberTheory.ModularForms.NormTrace

/-! # Constancy on the compactified analytic modular curve

Nonnegative orders are tested in the actual Γ₀(N) cusp parameters. They
give boundedness of every slash translate and hence a holomorphic modular
form of weight zero on the finite-index arithmetic subgroup.
-/

section
noncomputable section

namespace OggCES.J0

open UpperHalfPlane Function Filter ModularForm
open scoped MatrixGroups Manifold Topology ModularForm

def cuspGerm (N : ℕ) (f : ℍ → ℂ) (g : SL(2,ℤ)) : ℂ → ℂ :=
  cuspFunction (gammaZeroCuspWidth N g) (fun z : ℍ ↦ f (g • z))

private theorem periodic_of_translation {f : ℍ → ℂ} {h : ℝ} (hf : ∀ τ : ℍ, f (h +ᵥ τ) = f τ) :
    Periodic (f ∘ ofComplex) h := by
  intro w
  by_cases hw : 0 < w.im
  · have hwh : 0 < (w + h).im := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos hwh, ofComplex_apply_of_im_pos hw]
    convert hf ⟨w, hw⟩ using 2
    ext
    simp [add_comm]
  · have : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [comp_apply, ofComplex_apply_of_im_nonpos this,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

private theorem cusp_periodic {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z) (g : SL(2,ℤ)) :
    Periodic ((fun z : ℍ ↦ f (g • z)) ∘ ofComplex) (gammaZeroCuspWidth N g : ℝ) := by
  let w := gammaZeroCuspWidth N g
  have mem := (cusp_translation_mem_iff N w hN g).2 dvd_rfl
  apply periodic_of_translation
  intro z
  have he := inv _ mem (g • z)
  change f (g • ((w : ℝ) +ᵥ z)) = _
  rw [show (w : ℝ) = ((w : ℤ) : ℝ) by simp, ← modular_T_zpow_smul]
  simpa only [mul_smul, inv_smul_smul] using he

/-- A holomorphic Γ₀(N)-invariant function with no pole at any rational
cusp is constant. The value assigned to the cusp germ at zero is immaterial. -/
theorem eq_const_of_nonnegative_cusp_orders {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hol : MDiff f)
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z)
    (cusp : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N f g) 0 ∧
      0 ≤ meromorphicOrderAt (cuspGerm N f g) 0) : ∃ c : ℂ, f = Function.const ℍ c := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let F : ModularForm (CongruenceSubgroup.Gamma0 N) 0 := {
    toFun := f
    slash_action_eq' := by
      rintro _ ⟨g, hg, rfl⟩
      change f ∣[(0 : ℤ)] g = f
      simpa [SL_slash_def] using funext (inv g hg)
    holo' := hol
    bdd_at_cusps' := by
      intro c hc
      have incl : ((CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))) ≤ 𝒮ℒ := by
        rintro _ ⟨g, _, rfl⟩
        exact ⟨g, rfl⟩
      apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono incl)).mpr
      intro g _
      let w := gammaZeroCuspWidth N g
      have hpos : 0 < w := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left ..))
        (Nat.gcd_pos_of_pos_left _ hN)
      have hr : (0 : ℝ) < w := by exact_mod_cast hpos
      obtain ⟨l, hl⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (cusp g).1 (cusp g).2
      have hq := (Periodic.qParam_tendsto hr).comp tendsto_coe_atImInfty
      have hlim : Tendsto (fun z : ℍ ↦ f (g • z)) atImInfty (𝓝 l) := by
        convert hl.comp hq using 1
        exact funext fun z ↦ (eq_cuspFunction z hr.ne' (cusp_periodic hN inv g)).symm
      rw [SL_slash_def]
      simp only [neg_zero, zpow_zero, mul_one]
      exact hlim.isBigO_one ℝ }
  exact ModularForm.eq_const_of_weight_zero F

/-- Integer orders avoid the zero germ. This predicate uses the least
positive period at each cusp. -/
def HasCuspOrder (N : ℕ) (f : ℍ → ℂ) (g : SL(2,ℤ)) (k : ℤ) : Prop :=
  MeromorphicAt (cuspGerm N f g) 0 ∧ meromorphicOrderAt (cuspGerm N f g) 0 = k

private theorem cuspGerm_apply_of_ne_zero {q : ℂ} (hq : q ≠ 0)
    (N : ℕ) (f : ℍ → ℂ) (g : SL(2,ℤ)) :
    cuspGerm N f g q = f (g • ofComplex (Periodic.invQParam (gammaZeroCuspWidth N g) q)) :=
  Periodic.cuspFunction_eq_of_nonzero _ _ hq

theorem HasCuspOrder.div {N : ℕ} {f h : ℍ → ℂ} {g : SL(2,ℤ)} {i j : ℤ}
    (hf : HasCuspOrder N f g i) (hh : HasCuspOrder N h g j) :
    HasCuspOrder N (f/h) g (i-j) := by
  have germ : cuspGerm N (f/h) g =ᶠ[𝓝[≠] 0] cuspGerm N f g / cuspGerm N h g := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [Pi.div_apply, cuspGerm_apply_of_ne_zero (show q ≠ 0 from hq)]
  refine ⟨(MeromorphicAt.meromorphicAt_congr germ).mpr (hf.1.div hh.1), ?_⟩
  rw [meromorphicOrderAt_congr germ, meromorphicOrderAt_div hf.1 hh.1, hf.2, hh.2]
  norm_cast

theorem HasCuspOrder.pow {N : ℕ} {f : ℍ → ℂ} {g : SL(2,ℤ)} {i : ℤ}
    (hf : HasCuspOrder N f g i) (n : ℕ) : HasCuspOrder N (f^n) g (n*i) := by
  have germ : cuspGerm N (f^n) g =ᶠ[𝓝[≠] 0] (cuspGerm N f g)^n := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspGerm_apply_of_ne_zero (show q ≠ 0 from hq)]
  refine ⟨(MeromorphicAt.meromorphicAt_congr germ).mpr (hf.1.pow n), ?_⟩
  rw [meromorphicOrderAt_congr germ, meromorphicOrderAt_pow hf.1, hf.2]
  norm_cast

theorem HasCuspOrder.inv {N : ℕ} {f : ℍ → ℂ} {g : SL(2,ℤ)} {i : ℤ}
    (hf : HasCuspOrder N f g i) : HasCuspOrder N f⁻¹ g (-i) := by
  have germ : cuspGerm N f⁻¹ g =ᶠ[𝓝[≠] 0] (cuspGerm N f g)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspGerm_apply_of_ne_zero (show q ≠ 0 from hq)]
  refine ⟨(MeromorphicAt.meromorphicAt_congr germ).mpr hf.1.inv, ?_⟩
  rw [meromorphicOrderAt_congr germ, meromorphicOrderAt_inv, hf.2]
  norm_cast

/-- A unit whose only possible nonzero cusp orders are equal is constant.
According to their common sign, either the function or its inverse extends
holomorphically to every cusp. -/
theorem eq_const_of_single_cusp_order {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hol : MDiff f) (nz : ∀ z, f z ≠ 0)
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z)
    (k : ℤ) (orders : ∀ g, HasCuspOrder N f g 0 ∨ HasCuspOrder N f g k) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  by_cases hk : 0 ≤ k
  · apply eq_const_of_nonnegative_cusp_orders hN hol inv
    intro g
    rcases orders g with h | h
    · exact ⟨h.1, by simp [h.2]⟩
    · exact ⟨h.1, by rw [h.2]; exact_mod_cast hk⟩
  · have h := eq_const_of_nonnegative_cusp_orders hN (hol.inv nz)
      (fun g hg z ↦ congrArg Inv.inv (inv g hg z)) (fun g ↦ by
        rcases orders g with h | h
        · exact ⟨h.inv.1, by simp [h.inv.2]⟩
        · exact ⟨h.inv.1, by rw [h.inv.2]; exact_mod_cast (show 0 ≤ -k by omega)⟩)
    obtain ⟨c,he⟩ := h
    refine ⟨c⁻¹, funext fun z ↦ ?_⟩
    exact inv_injective (by simpa using congrFun he z)

theorem HasCuspOrder.const {c : ℂ} (hc : c ≠ 0) (N : ℕ) (g : SL(2,ℤ)) :
    HasCuspOrder N (Function.const ℍ c) g 0 := by
  have germ : cuspGerm N (Function.const ℍ c) g =ᶠ[𝓝[≠] 0] Function.const ℂ c := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [cuspGerm_apply_of_ne_zero (show q ≠ 0 from hq)]
    rfl
  refine ⟨(MeromorphicAt.meromorphicAt_congr germ).mpr (MeromorphicAt.const c _), ?_⟩
  rw [meromorphicOrderAt_congr germ]
  change meromorphicOrderAt (fun _ : ℂ ↦ c) 0 = 0
  simp [meromorphicOrderAt_const, hc]

/-- For a modular unit with orders constant on each denominator orbit,
the weighted degree is zero. Some positive power is a constant times
an actual weight-zero eta quotient. The multiplier works simultaneously
for every such function at the chosen level. -/
theorem modularUnit_degree_and_eta_power (N : ℕ) (hN : 0 < N) :
    ∃ m : ℕ, 0 < m ∧ ∀ (f : ℍ → ℂ) (y : LevelDivisors N → ℤ),
      MDiff f → (∀ z, f z ≠ 0) →
      (∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z) →
      (∀ g, HasCuspOrder N f g (y (cuspLevelDivisor N hN g))) →
      (∑ d : LevelDivisors N, (cuspMultiplicity N d.val : ℤ)*y d) = 0 ∧
      ∃ (a : ℕ → ℤ) (c : ℂ), (∑ d ∈ N.divisors, a d) = 0 ∧ c ≠ 0 ∧
        ∀ z : ℍ, f z ^ m = c * etaProduct N (fun d ↦ 24*a d) z := by
  classical
  obtain ⟨m,hm,realize⟩ := exists_etaProduct_at_all_cusps N hN
  lift m to ℕ using hm.le
  refine ⟨m, by exact_mod_cast hm, ?_⟩
  intro f y hol nz inv orders
  let base : LevelDivisors N := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hN.ne'⟩⟩
  let deg := ∑ d : LevelDivisors N, (cuspMultiplicity N d.val : ℤ)*y d
  let y' (d : LevelDivisors N) : ℤ := y d - if d = base then deg else 0
  have balanced : (∑ d : LevelDivisors N, (cuspMultiplicity N d.val : ℤ)*y' d) = 0 := by
    simp [y', mul_sub, Finset.sum_sub_distrib, mul_ite, base, cuspMultiplicity, deg]
  obtain ⟨a,weight,cusps⟩ := realize y' balanced
  let r := fun d ↦ 24*a d
  let E := etaProduct N r
  let R := f^m / E
  have ehol : MDiff E := etaProduct_holomorphic _ _
  have enz : ∀ z, E z ≠ 0 := etaProduct_ne_zero _ _
  have einv := etaProduct_invariant N r (by simp [r, ← Finset.mul_sum, weight])
    (fun d ↦ ⟨a d, rfl⟩)
  have ordR (g : SL(2,ℤ)) : HasCuspOrder N R g
      (if cuspLevelDivisor N hN g = base then (m:ℤ)*deg else 0) := by
    have hu : HasCuspOrder N E g ((m:ℤ)*y' (cuspLevelDivisor N hN g)) := cusps g
    have h := ((orders g).pow m).div hu
    by_cases hb : cuspLevelDivisor N hN g = base <;> simpa [y', hb, mul_sub] using h
  have rnz (z : ℍ) : R z ≠ 0 := div_ne_zero (pow_ne_zero _ (nz _)) (enz _)
  obtain ⟨c, hR⟩ := eq_const_of_single_cusp_order hN ((hol.pow m).div ehol enz) rnz
    (fun g hg z ↦ by change f (g • z)^m / E (g • z) = f z^m / E z; rw [inv _ hg, show E (g • z) = E z from einv _ hg z])
    ((m:ℤ)*deg) (fun g ↦ by
      by_cases hb : cuspLevelDivisor N hN g = base
      · exact Or.inr (by simpa [hb] using ordR g)
      · exact Or.inl (by simpa [hb] using ordR g))
  change R = Function.const ℍ c at hR
  have hc : c ≠ 0 := fun h ↦ rnz UpperHalfPlane.I ((congrFun hR UpperHalfPlane.I).trans h)
  have hbase : cuspLevelDivisor N hN (denominatorCusp 1) = base := by
    apply Subtype.ext
    simp [cuspLevelDivisor, denominatorCusp, base]
  have hRb : HasCuspOrder N R (denominatorCusp 1) ((m : ℤ)*deg) := by
    simpa [hbase] using ordR (denominatorCusp 1)
  have hRc : HasCuspOrder N R (denominatorCusp 1) 0 :=
    hR.symm ▸ HasCuspOrder.const hc _ _
  have he : (m : ℤ)*deg = 0 := WithTop.coe_injective (hRb.2.symm.trans hRc.2)
  refine ⟨(mul_eq_zero.mp he).resolve_left hm.ne', a, c, weight, hc, fun z ↦ ?_⟩
  exact (div_eq_iff (enz z)).mp (congrFun hR z)

end OggCES.J0
