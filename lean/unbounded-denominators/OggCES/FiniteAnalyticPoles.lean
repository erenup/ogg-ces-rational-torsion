module

public import OggCES.CongruenceTowerTranslation
public import OggCES.WeakOrbitPolynomial

/-! Finiteness and a uniform order bound for all interior poles of a meromorphic
modular function. No arithmetic hypothesis is imposed on the pole locations. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.AnalyticPoles

open Set Filter Function UpperHalfPlane ModularForm ModularGroup TraceCongruence
open scoped Topology MatrixGroups Modular

abbrev order (f : ℍ → ℂ) (z : ℍ) : WithTop ℤ := meromorphicOrderAt (f ∘ ofComplex) (z:ℂ)

theorem slash_order (f : ℍ → ℂ) (g : SL(2,ℤ)) (z : ℍ) :
    order (f ∣[(0:ℤ)] g) z = order f (g • z) := by
  have det : 0 < (g : GL (Fin 2) ℝ).val.det := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ)
    rw [Matrix.SpecialLinearGroup.det_mapGL]
    exact zero_lt_one
  have e : (f ∣[(0:ℤ)] g) ∘ ofComplex = (f ∘ ofComplex) ∘ meromorphicRootMobius g := by
    ext v
    simp [SL_slash_apply,meromorphicRootMobius]
  simpa only [order,e,meromorphicRootMobius,ofComplex_apply] using
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := f ∘ ofComplex) (meromorphicRootMobius_analytic g z)
      (deriv_smul_ne_zero (g := (g : GL (Fin 2) ℝ)) det z)

theorem eventually_analytic {f : ℍ → ℂ} {w : ℕ} (hw : 0 < w) (mer : MeromorphicInParameter w f) :
    ∀ᶠ z : ℍ in atImInfty, AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) := by
  obtain ⟨Y,hY,per⟩ := mer
  have hr : (0:ℝ) < w := by exact_mod_cast hw
  have tq : Tendsto (fun z : ℍ ↦ Periodic.qParam w z) atImInfty (𝓝[≠] 0) :=
    (Periodic.qParam_tendsto hr).comp tendsto_coe_atImInfty
  filter_upwards [tq.eventually hY.eventually_analyticAt] with z h
  apply (h.comp ((Periodic.differentiable_qParam : Differentiable ℂ (Periodic.qParam (w:ℝ))).analyticAt _)).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with v hv
  exact (by simpa only [comp_apply,ofComplex_apply_of_im_pos hv] using (per (ofComplex v)).symm)

/-- On a standard fundamental domain there are only finitely many poles,
with no upper bound on height imposed in the statement. -/
theorem finite_nonanalytic_in_fd {f : ℍ → ℂ} (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    {w : ℕ} (hw : 0 < w) (cus : MeromorphicInParameter w f) :
    {z : ℍ | z ∈ 𝒟 ∧ ¬AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ)}.Finite := by
  obtain ⟨y,above⟩ := (atImInfty_mem _).mp (eventually_analytic hw cus)
  let T := ((↑) : ℍ → ℂ) '' truncatedFundamentalDomain y
  have comp : IsCompact T := (isCompact_truncatedFundamentalDomain y).image continuous_coe
  have onT : MeromorphicOn (f ∘ ofComplex) T := by rintro _ ⟨z,_,rfl⟩; exact mer z
  have finite := comp.finite_sdiff_of_mem_codiscreteWithin (onT.eventually_codiscreteWithin_analyticAt _)
  apply (finite.preimage (f := ((↑) : ℍ → ℂ)) UpperHalfPlane.coe_injective.injOn).subset
  intro z hz
  have hy : z.im ≤ y := le_of_not_ge fun ge ↦ hz.2 (above z ge)
  exact ⟨⟨z,⟨hz.1,hy⟩,rfl⟩,hz.2⟩

theorem finite_poles_in_fd {f : ℍ → ℂ} (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    {w : ℕ} (hw : 0 < w) (cus : MeromorphicInParameter w f) :
    {z : ℍ | z ∈ 𝒟 ∧ order f z < 0}.Finite :=
  (finite_nonanalytic_in_fd mer hw cus).subset fun _ hz ↦
    ⟨hz.1,fun h ↦ hz.2.not_ge h.meromorphicOrderAt_nonneg⟩

theorem analytic_after_slash (f : ℍ → ℂ) (g : SL(2,ℤ)) (z : ℍ) :
    AnalyticAt ℂ ((f ∣[(0:ℤ)] g) ∘ ofComplex) (z:ℂ) ↔
      AnalyticAt ℂ (f ∘ ofComplex) ((g • z : ℍ):ℂ) := by
  have pull (F : ℍ → ℂ) (t : SL(2,ℤ)) (v : ℍ) (h : AnalyticAt ℂ (F ∘ ofComplex) ((t • v : ℍ):ℂ)) :
      AnalyticAt ℂ ((F ∣[(0:ℤ)] t) ∘ ofComplex) (v:ℂ) := by
    have ht : AnalyticAt ℂ (F ∘ ofComplex) (meromorphicRootMobius t v) := by
      simpa only [meromorphicRootMobius,ofComplex_apply] using h
    convert ht.comp (meromorphicRootMobius_analytic t v) using 1
    ext q
    simp [SL_slash_apply,meromorphicRootMobius]
  refine ⟨fun h ↦ ?_,pull f g z⟩
  have e := pull (f ∣[(0:ℤ)] g) g⁻¹ (g • z) (by simpa using h)
  simpa [← SlashAction.slash_mul] using e

/-- This larger finite set includes assigned values that prevent analyticity
at a removable singularity. It therefore allows pointwise pole clearing. -/
theorem finite_nonanalytic_j {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    (cus : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (f ∣[(0:ℤ)] g)) :
    (analyticJ '' {z : ℍ | ¬AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ)}).Finite := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  let I := SL(2,ℤ) ⧸ Γ
  let F (a : I) := f ∣[(0:ℤ)] a.out⁻¹
  let D (a : I) := analyticJ '' {z : ℍ | z ∈ 𝒟 ∧ ¬AnalyticAt ℂ (F a ∘ ofComplex) (z:ℂ)}
  have dF (a : I) : (D a).Finite := by
    obtain ⟨w,hw,p⟩ := cus a.out⁻¹
    apply (finite_nonanalytic_in_fd _ hw p).image
    intro z
    have hm : MeromorphicAt (f ∘ ofComplex) (meromorphicRootMobius a.out⁻¹ z) := by
      simpa only [meromorphicRootMobius,ofComplex_apply] using mer (a.out⁻¹ • z)
    apply (hm.comp_analyticAt (meromorphicRootMobius_analytic a.out⁻¹ z)).congr
    filter_upwards with q
    simp [meromorphicRootMobius,SL_slash_apply]
  apply (Set.finite_iUnion dF).subset
  rintro _ ⟨z,bad,rfl⟩
  obtain ⟨g,fd⟩ := exists_smul_mem_fd z
  let a : I := QuotientGroup.mk g
  have eqF : F a = f ∣[(0:ℤ)] g⁻¹ := by
    ext v
    simpa only [F,a,SL_slash_apply,neg_zero,zpow_zero,mul_one,WeakOrbit.branch] using WeakOrbit.branch_mk inv g v
  refine Set.mem_iUnion.mpr ⟨a,g • z,⟨fd,?_⟩,analyticJ_invariant g z⟩
  rw [eqF,analytic_after_slash,inv_smul_smul]
  exact bad

/-- Over a finite-index subgroup, retain both the j-value and the pole order.
The argument uses one truncated fundamental domain for each slash translate. -/
theorem finite_pole_data {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    (cus : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (f ∣[(0:ℤ)] g)) :
    ((fun z : ℍ ↦ (analyticJ z,(order f z).untop₀)) '' {z | order f z < 0}).Finite := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  let I := SL(2,ℤ) ⧸ Γ
  let F (a : I) := f ∣[(0:ℤ)] a.out⁻¹
  have mF (a : I) (z : ℍ) : MeromorphicAt (F a ∘ ofComplex) (z:ℂ) := by
    have h : MeromorphicAt (f ∘ ofComplex) (meromorphicRootMobius a.out⁻¹ z) := by
      simpa only [meromorphicRootMobius,ofComplex_apply] using mer (a.out⁻¹ • z)
    apply (h.comp_analyticAt (meromorphicRootMobius_analytic a.out⁻¹ z)).congr
    filter_upwards with v
    simp [F,meromorphicRootMobius,SL_slash_apply]
  let D (a : I) := (fun z : ℍ ↦ (analyticJ z,(order (F a) z).untop₀)) '' {z | z ∈ 𝒟 ∧ order (F a) z < 0}
  have dF (a : I) : (D a).Finite := by
    obtain ⟨w,hw,p⟩ := cus a.out⁻¹
    exact (finite_poles_in_fd (mF a) hw p).image _
  apply (Set.finite_iUnion dF).subset
  rintro _ ⟨z,neg,rfl⟩
  obtain ⟨g,fd⟩ := exists_smul_mem_fd z
  let a : I := QuotientGroup.mk g
  have eqF : F a = f ∣[(0:ℤ)] g⁻¹ := by
    ext v
    simpa only [F,a,SL_slash_apply,neg_zero,zpow_zero,mul_one,WeakOrbit.branch] using WeakOrbit.branch_mk inv g v
  have eqO : order (F a) (g • z) = order f z := by rw [eqF,slash_order,inv_smul_smul]
  exact Set.mem_iUnion.mpr ⟨a,g • z,⟨fd,eqO ▸ neg⟩,by simp only [analyticJ_invariant,eqO]⟩

/-- A common bound for all orders and a finite set of complex j-values above
which all poles occur. This applies to every meromorphic congruence generator,
as well as to meromorphic modular functions on arbitrary finite-index groups. -/
theorem finite_support_and_bound {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    (cus : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (f ∣[(0:ℤ)] g)) :
    ∃ (S : Finset ℂ) (M : ℕ), ∀ z : ℍ,
      (analyticJ z ∉ S → 0 ≤ order f z) ∧ ((-(M:ℤ)) : WithTop ℤ) ≤ order f z := by
  classical
  let hs := finite_pole_data inv mer cus
  let S := hs.toFinset
  let B := S.image Prod.snd
  let M := ∑ k ∈ B, k.natAbs
  refine ⟨S.image Prod.fst,M,fun z ↦ ?_⟩
  by_cases neg : order f z < 0
  · have mem : (analyticJ z,(order f z).untop₀) ∈ S := hs.mem_toFinset.mpr ⟨z,neg,rfl⟩
    have inS := Finset.mem_image_of_mem Prod.fst mem
    have bound : (order f z).untop₀.natAbs ≤ M :=
      Finset.single_le_sum (f := Int.natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_image_of_mem Prod.snd mem)
    have nonTop : order f z ≠ ⊤ := (neg.trans_le le_top).ne
    have le : -(M:ℤ) ≤ (order f z).untop₀ := by omega
    refine ⟨fun notin ↦ (notin inS).elim,?_⟩
    rw [← WithTop.coe_untop₀_of_ne_top nonTop]
    exact_mod_cast le
  · have pos := le_of_not_gt neg
    refine ⟨fun _ ↦ pos,le_trans ?_ pos⟩
    exact_mod_cast (show -(M:ℤ) ≤ 0 by omega)

theorem congruence_finite_support {f : ℍ → ℂ} (hf : IsCongruenceMeromorphicFunction f) :
    ∃ (S : Finset ℂ) (M : ℕ), ∀ z : ℍ,
      (analyticJ z ∉ S → 0 ≤ order f z) ∧ ((-(M:ℤ)) : WithTop ℤ) ≤ order f z := by
  obtain ⟨⟨n,hn,inv⟩,mer,cus⟩ := hf
  let _ : NeZero n := ⟨hn.ne'⟩
  exact finite_support_and_bound (Γ := CongruenceSubgroup.Gamma n) inv mer cus

end OggCES.J0.AnalyticPoles
