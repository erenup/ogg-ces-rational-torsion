import OggCES.ActualIntegralUnitComparison
import OggCES.MeromorphicModularity

/-! # Two-term eta products and meromorphicity at the cusp width -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open CongruenceSubgroup ModularForm UpperHalfPlane Function Filter IntegralFourier FourierDivisor
open scoped MatrixGroups Manifold Topology

/-- Weight +1 at d and −1 at e. This also covers d = e. -/
def pair (d e k : ℕ) : ℤ := (if k = d then 1 else 0) - (if k = e then 1 else 0)

theorem weighted_pair {N d e : ℕ} (hd : d ∈ N.divisors) (he : e ∈ N.divisors) (f : ℕ → ℤ) (w : ℤ) :
    ∑ k ∈ N.divisors, f k * (w * pair d e k) = (f d-f e)*w := by
  simp [pair,mul_sub,mul_ite,Finset.sum_sub_distrib,hd,he,sub_mul]

theorem pair_sum {N d e : ℕ} (hd : d ∈ N.divisors) (he : e ∈ N.divisors) :
    ∑ k ∈ N.divisors, pair d e k = 0 := by
  simpa using weighted_pair hd he (fun _ ↦ 1) 1

theorem pair_product {N d e : ℕ} (hd : d ∈ N.divisors) (he : e ∈ N.divisors) (w : ℤ) (z : ℍ) :
    etaProduct N (fun k ↦ w*pair d e k) z = (eta ((d:ℂ)*z)/eta ((e:ℂ)*z))^w := by
  let a (k : ℕ) := eta ((k:ℂ)*z)
  have nz (k : ℕ) (hk : k ∈ N.divisors) : a k ≠ 0 := eta_ne_zero
    (by simpa [Complex.mul_im] using mul_pos (show (0:ℝ)<k by exact_mod_cast Nat.pos_of_mem_divisors hk) z.im_pos)
  change (∏ k ∈ N.divisors, a k^(w*pair d e k)) = (a d/a e)^w
  calc _ = ∏ k ∈ N.divisors, (if k=d then (a d)^w else 1)/(if k=e then (a e)^w else 1) := by
              apply Finset.prod_congr rfl
              intro k hk
              rw [pair,mul_sub,zpow_sub₀ (nz k hk)]
              have term (j : ℕ) : (a k)^(w*(if k=j then 1 else 0:ℤ)) =
                  if k=j then (a j)^w else 1 := by
                by_cases h : k=j
                · subst j; simp
                · simp [h]
              rw [term,term]
       _ = _ := by simp [Finset.prod_div_distrib,hd,he,div_zpow]

theorem pair_euler {N d e : ℕ} (hd : d ∈ N.divisors) (he : e ∈ N.divisors) (w : ℤ) (n : ℕ) :
    etaExponent N (fun k ↦ w*pair d e k) n = w*((if d∣n then 1 else 0)-(if e∣n then 1 else 0)) := by
  simp [etaExponent,pair,mul_sub,mul_ite,Finset.sum_sub_distrib,hd,he]

/-- Meromorphicity of a positive power at the actual Γ₀(N) cusp width
descends to a holomorphic invariant root at that same width. -/
theorem cusp_of_power {N n : ℕ} (pos : 0 < N) (degree : 0 < n) {H : ℍ → ℂ} (hol : MDiff H)
    (inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ, H (g • z) = H z) (g : SL(2,ℤ))
    (mer : MeromorphicAt (cuspGerm N (H^n) g) 0) : MeromorphicAt (cuspGerm N H g) 0 := by
  let w := gammaZeroCuspWidth N g
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ pos)
  let F := fun z : ℍ ↦ H (g • z)
  have df : MDiff F := hol.comp (mdifferentiable_smul (g := g)
    (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det:ℝ); simp))
  have high : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (F ∘ ofComplex) z := by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    exact (UpperHalfPlane.mdifferentiable_iff.mp df).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have diff := Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero
    (by exact_mod_cast hw : (0:ℝ)<w) (RationalUnit.cuspPeriod pos inv g) high
  have germ : (cuspGerm N H g)^n =ᶠ[𝓝[≠] (0:ℂ)] cuspGerm N (H^n) g := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspGerm,cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ (show q≠0 from hq)]
  exact meromorphicAt_of_pow_at_cusp degree diff ((MeromorphicAt.meromorphicAt_congr germ).mpr mer)

/-- A weight-zero 8a eta quotient with integral leading exponent and
verified invariance realizes its Euler exponents on the rational curve. -/
theorem rational_eta_eight {N : ℕ} (pos : 0 < N) (a : ℕ → ℤ) (weight : ∑ d ∈ N.divisors, a d = 0)
    (b : ℤ) (ord : ∑ d ∈ N.divisors, (d:ℤ)*(8*a d) = 24*b)
    (inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ,
      etaProduct N (fun d ↦ 8*a d) (g • z) = etaProduct N (fun d ↦ 8*a d) z) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (etaProduct N (fun d ↦ 8*a d)) ∧
      openDivisor pos.ne' f = 0 ∧ ∀ n>0, PadicDisc.rationalFourierPattern 3 N f n =
        (etaExponent N (fun d ↦ 8*a d) n : ZMod 3) := by
  let r := fun d ↦ 8*a d
  let H := etaProduct N r
  have cube : H^3 = etaProduct N (fun d ↦ 24*a d) := by
    funext z
    change (∏ d ∈ N.divisors, (eta ((d:ℂ)*z))^(8*a d))^3 = _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro d _
    rw [← zpow_natCast,← zpow_mul]
    congr 1
    ring
  have cusps (g : SL(2,ℤ)) : MeromorphicAt (cuspGerm N H g) 0 := by
    apply cusp_of_power pos (by decide : 0 < 3) (etaProduct_holomorphic N r) inv g
    rw [cube]
    exact (etaProduct_order_at_gammaZero_cusp N pos g a weight).1
  obtain ⟨u,h1,series⟩ := normalizedEtaProduct_qExpansion_integral N r b ord
  have value (z : ℍ) : normalizedEtaProduct N r b z = etaUnitAtZero N r (Periodic.qParam 1 z) := by
    rw [normalizedEtaProduct,etaProduct_eq_leading_mul_unit N r b ord]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _))
  have holq := (analyticAt_etaUnitAtZero N r).congr (normalizedEtaProduct_germ_of_values N r b value).symm
  let A := RationalUnit.comparison 3 pos
  obtain ⟨f,rep⟩ := A.rationalLift H b u (etaProduct_holomorphic N r) (etaProduct_ne_zero N r)
    inv cusps h1 holq series
  refine ⟨f,rep.1,A.open_divisor _ _ rep (etaProduct_holomorphic N r) (etaProduct_ne_zero N r),fun n hn ↦ ?_⟩
  exact (A.integral_expansion _ _ rep b u h1 holq series n hn).trans
    (padic_pattern_of_eta_qExpansion 3 u.val series value n hn)

end OggCES.J0.TernaryUnits
