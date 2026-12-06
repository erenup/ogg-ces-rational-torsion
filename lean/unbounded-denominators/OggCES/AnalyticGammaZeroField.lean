module

public import OggCES.AnalyticModularPolynomial

/-! # Rational expressions in j(z) and j(Nz)

Interpolation on the Γ₀(N) cosets gives a bivariate rational expression for a
holomorphic modular function with meromorphic cusp expansions. Its denominator
is nonzero away from collisions between the j(Nz) branches.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0

open Polynomial Filter Function UpperHalfPlane
open scoped Topology MatrixGroups Manifold

local instance (N : ℕ) : DecidableEq (GammaZeroCosets N) := Classical.decEq _

local instance (N : ℕ) [NeZero N] : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex

/-- The branch functions are simultaneously pairwise distinct at some point. -/
theorem exists_analyticJBranch_separating_point (N : ℕ) [NeZero N] (hn : 0 < N) :
    ∃ z : ℍ, Injective (fun a : GammaZeroCosets N ↦ analyticJBranch hn a z) := by
  classical
  let H := {z : ℂ | 0 < z.im}
  have hol (a : GammaZeroCosets N) : AnalyticOnNhd ℂ (analyticJBranch hn a ∘ ofComplex) H :=
    (UpperHalfPlane.mdifferentiable_iff.mp (branchInRing hn a).property.1).analyticOnNhd isOpen_upperHalfPlaneSet
  have ev (a b : GammaZeroCosets N) : ∀ᶠ z in 𝓝[≠] Complex.I,
      analyticJBranch hn a (ofComplex z) = analyticJBranch hn b (ofComplex z) → a=b := by
    by_cases h : a=b
    · exact Eventually.of_forall fun _ _ ↦ h
    · simp only [h, imp_false]
      apply not_frequently.mp
      intro freq
      have he := (hol a).eqOn_of_preconnected_of_frequently_eq (hol b)
        (convex_halfSpace_im_gt 0).isPreconnected (show Complex.I ∈ H by simp [H]) freq
      apply h
      apply analyticJBranch_injective hn
      exact funext fun z ↦ by simpa [Function.comp_def] using he z.im_pos
  have E : ∀ᶠ z in 𝓝[≠] Complex.I, ∀ a b : GammaZeroCosets N,
      analyticJBranch hn a (ofComplex z) = analyticJBranch hn b (ofComplex z) → a=b :=
    eventually_all.mpr (fun a ↦ eventually_all.mpr (ev a))
  obtain ⟨z,hz⟩ := E.exists
  exact ⟨ofComplex z,fun _ _ ↦ hz _ _⟩

private def orbitValue {N : ℕ} (f : ℍ → ℂ) (a : GammaZeroCosets N) (z : ℍ) := f (a.out⁻¹ • z)

private theorem orbitValue_transform {N : ℕ} {f : ℍ → ℂ}
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z)
    (a : GammaZeroCosets N) (g : SL(2,ℤ)) (z : ℍ) :
    orbitValue f a (g • z) = orbitValue f (g⁻¹ • a) z := by
  have mk (u : SL(2,ℤ)) (w : ℍ) : orbitValue f (QuotientGroup.mk u : GammaZeroCosets N) w = f (u⁻¹ • w) := by
    obtain ⟨h,e⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma0 N) u
    rw [orbitValue,e,mul_inv_rev,mul_smul]
    exact inv _ (Subgroup.inv_mem _ h.property) _
  induction a using QuotientGroup.induction_on with
  | _ a =>
    change orbitValue f (QuotientGroup.mk a : GammaZeroCosets N) (g • z) =
      orbitValue f (QuotientGroup.mk (g⁻¹*a) : GammaZeroCosets N) z
    simp only [mk,mul_inv_rev,inv_inv,mul_smul]

private def interpolation {N : ℕ} [NeZero N] (hn : 0 < N) (U : GammaZeroCosets N → cuspRing N) :
    (cuspRing N)[X] := by
  classical
  exact ∑ a, C (U a) * ∏ b, (if a = b then 1 else X - C (branchInRing hn b))

private theorem interpolation_eval {N : ℕ} [NeZero N] (hn : 0 < N) (U : GammaZeroCosets N → cuspRing N) (z : ℍ) :
    ((interpolation hn U).map (cuspRing N).subtype).map (Pi.evalRingHom _ z) =
      ∑ a, C ((U a).val z) * ∏ b, (if a=b then 1 else X-C (analyticJBranch hn b z) : ℂ[X]) := by
  classical
  simp [interpolation,Polynomial.map_sum,Polynomial.map_prod,apply_ite,branchInRing]

private theorem interpolation_invariant {N : ℕ} [NeZero N] (hn : 0 < N) (U : GammaZeroCosets N → cuspRing N)
    (trans : ∀ a (g : SL(2,ℤ)) (z : ℍ), (U a).val (g • z) = (U (g⁻¹ • a)).val z) :
    ∃ F : ℂ[X][X], ∀ z : ℍ, F.map (Polynomial.evalRingHom (analyticJ z)) =
      ((interpolation hn U).map (cuspRing N).subtype).map (Pi.evalRingHom _ z) := by
  classical
  obtain ⟨F,hF⟩ := liftInvariantPolynomial hn (interpolation hn U) (by
    intro g z
    rw [interpolation_eval,interpolation_eval]
    simp_rw [trans,analyticJBranch_transform]
    let e : Equiv.Perm (GammaZeroCosets N) := MulAction.toPerm g⁻¹
    let k := fun a b : GammaZeroCosets N ↦ if a=b then (1:ℂ[X]) else X-C (analyticJBranch hn b z)
    have prod (a : GammaZeroCosets N) : (∏ b : GammaZeroCosets N, (if a=b then 1 else X-C (analyticJBranch hn (g⁻¹ • b) z) : ℂ[X])) =
        ∏ b, k (e a) b := by
      rw [← Equiv.prod_comp e (k (e a))]
      simp [k,e]
    simp_rw [prod]
    exact Equiv.sum_comp e (fun a ↦ C ((U a).val z) * ∏ b, k a b))
  refine ⟨F,fun z ↦ ?_⟩
  rw [← hF,Polynomial.map_map]
  rfl

private theorem interpolation_at_branch {N : ℕ} [NeZero N] (hn : 0 < N) (U : GammaZeroCosets N → cuspRing N)
    (a : GammaZeroCosets N) (z : ℍ) :
    (((interpolation hn U).map (cuspRing N).subtype).map (Pi.evalRingHom _ z)).eval (analyticJBranch hn a z) =
      (U a).val z * ∏ b, (if a=b then 1 else analyticJBranch hn a z - analyticJBranch hn b z) := by
  classical
  rw [interpolation_eval,Polynomial.eval_finsetSum,Finset.sum_eq_single a]
  · simp [Polynomial.eval_prod,apply_ite]
  · intro b _ hba
    rw [Polynomial.eval_mul,Polynomial.eval_prod]
    have zero := Finset.prod_eq_zero (s := (Finset.univ : Finset (GammaZeroCosets N))) (i := a)
      (f := fun c ↦ (if b=c then 1 else X-C (analyticJBranch hn c z) : ℂ[X]).eval (analyticJBranch hn a z))
      (Finset.mem_univ _) (by simp [hba])
    rw [zero,mul_zero]
  · simp

/-- A Γ₀(N)-invariant function holomorphic on ℍ and meromorphic at every
cusp in the common width N admits a rational expression in j(z),j(Nz).
Cross multiplication holds on all of ℍ, including denominator zeros. -/
theorem gammaZero_holomorphic_function_rational (N : ℕ) [NeZero N] {f : ℍ → ℂ} (hol : MDiff f)
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z)
    (mer : ∀ g : SL(2,ℤ), MeromorphicAt (cuspFunction N (fun z : ℍ ↦ f (g • z))) 0) :
    let hn := Nat.pos_of_ne_zero (NeZero.ne N)
    ∃ A B : ℂ[X][X],
      (∃ z : ℍ, (B.map (Polynomial.evalRingHom (analyticJ z))).eval (analyticJ (dilatePoint N hn z)) ≠ 0) ∧
      ∀ z : ℍ, f z * (B.map (Polynomial.evalRingHom (analyticJ z))).eval (analyticJ (dilatePoint N hn z)) =
        (A.map (Polynomial.evalRingHom (analyticJ z))).eval (analyticJ (dilatePoint N hn z)) := by
  classical
  let hn := Nat.pos_of_ne_zero (NeZero.ne N)
  let a : GammaZeroCosets N := QuotientGroup.mk 1
  let U (b : GammaZeroCosets N) : cuspRing N := ⟨orbitValue f b, hol.comp
    (mdifferentiable_smul (g := (b.out⁻¹ : SL(2,ℤ))) (by
      change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ _).det : ℝ)
      rw [Matrix.SpecialLinearGroup.det_mapGL]
      exact zero_lt_one)), mer _⟩
  obtain ⟨A,hA⟩ := interpolation_invariant hn U (orbitValue_transform inv)
  obtain ⟨B,hB⟩ := interpolation_invariant hn (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  have ea (z : ℍ) : analyticJBranch hn a z = analyticJ (dilatePoint N hn z) := by simp [a,analyticJBranch_mk]
  have eu (z : ℍ) : (U a).val z = f z := by
    obtain ⟨h,e⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma0 N) (1 : SL(2,ℤ))
    change f ((QuotientGroup.mk 1 : GammaZeroCosets N).out⁻¹ • z) = _
    rw [e,one_mul]
    exact inv _ (Subgroup.inv_mem _ h.property) _
  refine ⟨A,B,?_,fun z ↦ ?_⟩
  · obtain ⟨z,hz⟩ := exists_analyticJBranch_separating_point N hn
    refine ⟨z,?_⟩
    rw [hB,← ea,interpolation_at_branch]
    simp only [OneMemClass.coe_one,Pi.one_apply,one_mul]
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    split_ifs with e
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (fun h ↦ e (hz h))
  · rw [hB,hA,← ea,interpolation_at_branch,interpolation_at_branch,eu]
    simp

end OggCES.J0
