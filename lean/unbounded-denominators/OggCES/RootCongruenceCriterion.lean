module

public import OggCES.AlgebraicRootExpansion
public import OggCES.ClearedRootModularity
public import OggCES.PoleClearing

/-! Applying the integer unbounded-denominators statement to a cleared
root and recovering the original meromorphic function, including its values
at the zeros of the clearing form. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.RootCongruence

open UpperHalfPlane ModularForm Function Filter PowerSeries TraceCongruence IsDedekindDomain
open scoped Topology MatrixGroups Manifold NumberField

/-- A nonzero clearing polynomial gives a genuinely nonzero modular form. -/
theorem clearingForm_nonzero {P : Polynomial ℤ} (hp : P ≠ 0) :
    ∃ z : ℍ, PoleClearing.clearingForm P z ≠ 0 := by
  have hm : P.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hp
  obtain ⟨z,hz⟩ := exists_polynomial_analyticJ_ne_zero hm
  refine ⟨z,?_⟩
  rw [PoleClearing.clearingForm_apply, PoleClearing.denominator_eq, ← Polynomial.eval_map]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) (discriminant_ne_zero z))) hz

/-- A meromorphic normal form has the same congruence transformations as its
cleared quotient, even where that quotient evaluates pointwise to 0/0. -/
theorem cancel_clearing {k : ℤ} {d F : ℍ → ℂ} {R : ℂ → ℂ}
    (normal : MeromorphicNFOn R {z | 0 < z.im}) (dh : MDiff d)
    (dn : ∃ z : ℍ, d z ≠ 0) (dc : d ∈ congruence k) (fc : F ∈ congruence k)
    (eqn : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] ((d ∘ ofComplex) * R)) :
    (fun z : ℍ ↦ R z) ∈ congruence 0 := by
  let D := d ∘ ofComplex
  have hol : AnalyticOnNhd ℂ D {z | 0 < z.im} := fun z hz ↦
    (UpperHalfPlane.mdifferentiable_iff.mp dh).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have nz (z : ℍ) : ∀ᶠ x in 𝓝[≠] (z:ℂ), D x ≠ 0 := by
    by_contra! h
    have zero := hol.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos h
    obtain ⟨w,hw⟩ := dn
    exact hw (by simpa [D] using zero w.im_pos)
  let Q := F / d
  have eqQ (z : ℍ) : Q ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] R := by
    filter_upwards [eqn z,nz z] with x hx hn
    change F (ofComplex x) = d (ofComplex x) * R x at hx
    exact (div_eq_iff hn).mpr (hx.trans (mul_comm ..))
  obtain ⟨m,hm,inv⟩ := congruence_div fc dc
  refine ⟨m,hm, fun g hg ↦ ?_⟩
  have qinv (z : ℍ) : Q (g • z) = Q z := by
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrFun (inv g hg) z
  have rinv (z : ℍ) := meromorphicRoot_invariant_of_germs normal g (fun w ↦ by
    filter_upwards [(meromorphicRootMobius_punctured g w).eventually (eqQ (g • w)),eqQ w] with x atg atx
    change R (meromorphicRootMobius g x) = R x
    rw [← atg, ← atx]
    simpa [meromorphicRootMobius] using qinv (ofComplex x)) z
  simpa [SL_slash_def] using funext rinv

/-- Check the number-field bounded-denominator input of CDT at finite places,
then apply integer CDT to traces of the cleared forms. -/
theorem congruence_of_local_bounds {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ) (k : ℤ) (h : ℕ) (hh : 0 < h) (p : PowerSeries K)
    (bad : Finset (HeightOneSpectrum (𝓞 K)))
    (good : ∀ v ∉ bad, RootDenominators.IntegralAt v p)
    (bound : ∀ v ∈ bad, ∃ a : ℕ, 0 < a ∧ RootDenominators.IntegralAt v (a • p))
    (F : Gal(K/ℚ) → ℍ → ℂ)
    (modular : ∀ s, ∃ (Γ : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
      Γ.FiniteIndex ∧ (∀ g, 0 < w g) ∧ F s ∈ weakForms Γ k w)
    (expan : ∀ s, Expansion h (fun n ↦ ι (s (p.coeff n))) (F s)) : F 1 ∈ congruence k := by
  obtain ⟨a,ha,u,hu⟩ := RootDenominators.bounded_series_of_finite_bad p bad good bound
  let G (s : Gal(K/ℚ)) := (a : ℂ) • F s
  have gg (s) := modular s
  have gm (s) : ∃ (Γ : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
      Γ.FiniteIndex ∧ (∀ g, 0 < w g) ∧ G s ∈ weakForms Γ k w := by
    obtain ⟨Γ,w,fi,hw,hf⟩ := gg s
    exact ⟨Γ,w,fi,hw,(weakForms Γ k w).smul_mem (a:ℂ) hf⟩
  have coeffs (i : ℕ) : (u.coeff i : K) = (a:K) * p.coeff i := by
    have hc := congrArg (coeff i) hu
    simpa [nsmul_eq_mul] using hc
  have ge (s) : Expansion h (fun n ↦ ι (s (u.coeff n))) (G s) := by
    intro z
    simpa only [coeffs,map_mul,map_natCast, mul_assoc, G, Pi.smul_apply, smul_eq_mul] using
      (expan s z).mul_left (a:ℂ)
  have hc := numberField_of_conjugates cdt ι k h hh (fun n ↦ u.coeff n) G gm ge
  have nz : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  simpa [G,smul_smul, nz] using (congruence k).smul_mem (a:ℂ)⁻¹ hc

/-- Weak modularity of a cleared root from congruence of its radicand. The
finite-index subgroup for the root is the kernel of its character. -/
theorem weakForm_of_cleared_power {n : ℕ} (hn : 0 < n) {k : ℤ}
    {f R : ℂ → ℂ} {d F : ℍ → ℂ}
    (base : IsCongruenceMeromorphicFunction fun z : ℍ ↦ f z)
    (normal : MeromorphicNFOn R {z | 0 < z.im}) (nonzero : ∃ z : ℍ, R z ≠ 0)
    (power : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] f)
    (dc : d ∈ congruence k) (cuspsd : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧
      MeromorphicInParameter w (d ∣[k] g)) (hol : MDiff F)
    (prod : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] ((d ∘ ofComplex) * R)) :
    (∃ (H : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
      H.FiniteIndex ∧ (∀ g, 0 < w g) ∧ F ∈ weakForms H k w) ∧
      (∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w ((fun z : ℍ ↦ R z) ∣[(0:ℤ)] g)) := by
  obtain ⟨⟨m,hm,inv⟩,_,cusps⟩ := base
  let Γ := CongruenceSubgroup.Gamma m
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨χ,trans,fi,_⟩ := meromorphicRoot_character (Γ := Γ) hn normal power nonzero
    (fun g z ↦ by simpa [SL_slash_def] using congrFun (inv g.val g.property) z)
  let H := χ.ker.map Γ.subtype
  have hi : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_iff.mp fi) (Subgroup.finiteIndex_iff.mp inferInstance)
  have ri : ∀ g ∈ H, ∀ z : ℍ, R ((g • z : ℍ):ℂ) = R z := by
    rintro _ ⟨g,hg,rfl⟩ z
    simpa [show χ g = 1 from hg] using trans g z
  have cr := meromorphicRoot_at_all_cusps hn normal power hi ri cusps
  obtain ⟨M,hM,di⟩ := dc
  obtain ⟨fi',w,hw,wf⟩ := weakForms_of_cleared_germs hi hM (R := fun z : ℍ ↦ R z)
    (fun g hg ↦ by simpa [SL_slash_def] using funext (ri g hg)) di cr cuspsd hol (fun z ↦ by
      filter_upwards [prod z, mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)]
        with x hx pos
      simpa [ofComplex_apply_of_im_pos pos] using hx)
  exact ⟨⟨_,w,fi',hw,wf⟩,cr⟩

/-- Application of integer CDT to the conjugates of an actual cleared root. It
starts from the modularity and cusp germs of the *radicands*, the local bounds of
the cleared expansion, and the analytic extensions across their poles. -/
theorem meromorphic_root_of_integerCDT {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ) {n : ℕ} (hn : 0 < n) (k : ℤ)
    (h : ℕ) (hh : 0 < h) (p : PowerSeries K) (bad : Finset (HeightOneSpectrum (𝓞 K)))
    (good : ∀ v ∉ bad, RootDenominators.IntegralAt v p)
    (bound : ∀ v ∈ bad, ∃ a : ℕ, 0 < a ∧ RootDenominators.IntegralAt v (a • p))
    (f R : Gal(K/ℚ) → ℂ → ℂ) (d F : Gal(K/ℚ) → ℍ → ℂ)
    (base : ∀ s, IsCongruenceMeromorphicFunction fun z : ℍ ↦ f s z)
    (normal : ∀ s, MeromorphicNFOn (R s) {z | 0 < z.im}) (nonzero : ∀ s, ∃ z : ℍ, R s z ≠ 0)
    (power : ∀ s (z : ℍ), (R s)^n =ᶠ[𝓝[≠] (z:ℂ)] f s)
    (dc : ∀ s, d s ∈ congruence k)
    (cuspsd : ∀ s (g : SL(2,ℤ)), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (d s ∣[k] g))
    (dh : MDiff (d 1)) (dn : ∃ z : ℍ, d 1 z ≠ 0) (hol : ∀ s, MDiff (F s))
    (prod : ∀ s (z : ℍ), F s ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] ((d s ∘ ofComplex) * R s))
    (expan : ∀ s, Expansion h (fun i ↦ ι (s (p.coeff i))) (F s)) :
    IsCongruenceMeromorphicFunction fun z : ℍ ↦ R 1 z := by
  have w s := weakForm_of_cleared_power hn (base s) (normal s) (nonzero s) (power s) (dc s)
    (cuspsd s) (hol s) (prod s)
  have fc := congruence_of_local_bounds cdt ι k h hh p bad good bound F (fun s ↦ (w s).1) expan
  refine ⟨cancel_clearing (normal 1) dh dn (dc 1) fc (prod 1), fun z ↦ ?_, (w 1).2⟩
  apply ((normal 1).meromorphicOn (z:ℂ) z.im_pos).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with x hx
  simp [ofComplex_apply_of_im_pos hx]

/-- The analytic description of the manuscript's arithmetic congruence
functions: principal congruence symmetry, meromorphic cusp germs, and algebraic
coefficients in a Laurent expansion in a positive integral cusp width. -/
def ArithmeticCongruenceFunction (r : ℍ → ℂ) : Prop :=
  IsCongruenceMeromorphicFunction r ∧
    ∃ (w : ℕ) (Y U : ℂ → ℂ) (t : ℤ) (c : ℂ), 0 < w ∧
      (∀ z : ℍ, r z = Y (Periodic.qParam w z)) ∧ AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
      (Y =ᶠ[𝓝[≠] 0] fun q ↦ q^t * c * U q) ∧
      ∀ i, IsAlgebraic ℚ (c * (taylorAtZero U).coeff i)

/-- Passing to an unramified punctured q-coordinate preserves the radical
equation of meromorphic normal forms. -/
theorem cusp_power_germ {f R : ℂ → ℂ} {n w : ℕ}
    (nf : MeromorphicNFOn f {z | 0 < z.im}) (nr : MeromorphicNFOn R {z | 0 < z.im})
    (pow : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] f) (hw : 0 < w) {Y B : ℂ → ℂ}
    (repr : ∀ z : ℍ, R z = Y (Periodic.qParam w z))
    (rad : cuspFunction w (fun z : ℍ ↦ f z) =ᶠ[𝓝[≠] 0] B) : Y^n =ᶠ[𝓝[≠] 0] B := by
  have nrf : MeromorphicNFOn (R^n) {z | 0 < z.im} := by
    simpa only [zpow_natCast] using nr.zpow (n := (n : ℤ))
  have epow (z : ℍ) : R z^n = f z :=
    (((nrf z.im_pos).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (nf z.im_pos)).mp (pow z)).eq_of_nhds
  have hr : 0 < (w:ℝ) := by exact_mod_cast hw
  have small : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 := mem_nhdsWithin_of_mem_nhds (by
    simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  filter_upwards [rad,small,self_mem_nhdsWithin] with q hq lq q0
  let x := Periodic.invQParam (w:ℝ) q
  have pos : 0 < x.im := Periodic.im_invQParam_pos_of_norm_lt_one hr lq q0
  let z : ℍ := ⟨x,pos⟩
  have e : Periodic.qParam w z = q := Periodic.qParam_right_inv hr.ne' q0
  change Y q^n = _
  have vr := repr z
  rw [e] at vr
  rw [← vr, epow z]
  simpa [cuspFunction,Periodic.cuspFunction_eq_of_ne_zero _ _ q0,z,x,ofComplex_apply_of_im_pos pos] using hq

/-- Recover the algebraic Laurent coefficients of a congruence root from the
radicand's expansion in a common parameter. Only the radicand is required to
have a prescribed coefficient field. -/
theorem arithmetic_of_radicand {K : Type*} [Field K] [NumberField K] (ι : K →ₐ[ℚ] ℂ)
    {f R : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (rf : IsCongruenceMeromorphicFunction fun z : ℍ ↦ R z)
    (nf : MeromorphicNFOn f {z | 0 < z.im}) (nr : MeromorphicNFOn R {z | 0 < z.im})
    (pow : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] f)
    (w : ℕ) (hw : 0 < w) (Y : ℂ → ℂ) (mer : MeromorphicAt Y 0)
    (repr : ∀ z : ℍ, R z = Y (Periodic.qParam w z))
    (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (A0 : A 0 = 1) (b : ℤ) (a : K) (ha : a ≠ 0)
    (p : PowerSeries K) (hp : PowerSeries.map ι.toRingHom p = taylorAtZero A)
    (rad : cuspFunction w (fun z : ℍ ↦ f z) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * ι a * A q) :
    ArithmeticCongruenceFunction fun z : ℍ ↦ R z := by
  have pyr := cusp_power_germ nf nr pow hw repr rad
  obtain ⟨t,c,U,S,_,cp,hu,U0,yu,sU,_⟩ := RootExpansion.root_laurent ι.toRingHom hn mer hA A0 b a ha p hp pyr
  refine ⟨rf,w,Y,U,t,c,hw,repr,hu,U0,yu,fun i ↦ ?_⟩
  have hc : IsAlgebraic ℚ c := IsAlgebraic.of_pow hn (cp ▸ (Algebra.IsAlgebraic.isAlgebraic a).algHom ι)
  rw [← sU,coeff_map]
  exact isAlgebraic_iff_isIntegral.mpr (hc.isIntegral.mul ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (S.coeff i)).algHom ι).isIntegral)

end OggCES.J0.RootCongruence
