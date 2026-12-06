module

public import OggCES.LaurentBranchField
public import OggCES.WeakOrbitDescent
public import OggCES.RationalCuspGerm

/-! A number-field expansion at one cusp of a finite-index, weight-zero
weak modular function gives arithmetic Laurent expansions at every cusp.
The field at a new cusp is constructed from the branch, and may be larger. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.WeakOrbit
open Polynomial UpperHalfPlane ModularForm TraceCongruence Function LaurentEvaluation Filter
open scoped MatrixGroups Topology Polynomial

private theorem analytic_equation {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ)
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w)
    {h : ℕ} (hh : 0 < h) (a : ℕ → K) (coeff : Expansion h (ι ∘ a) f) :
    ∃ Q : K[X][X], Q.Monic ∧ ∀ z : ℍ,
      ((Q.map (mapRingHom ι)).map (evalRingHom (analyticJ z))).eval (f z) = 0 := by
  obtain ⟨Q,hQ,_,_,conj⟩ := equation_all_embeddings ι hw hf hh a coeff
  refine ⟨Q,hQ,fun z ↦ ?_⟩
  have h := LaurentEvaluation.eval₂vars (Periodic.qParam_ne_zero _)
    (evaluate_j hh z) (evaluates_fourier coeff z) (Q.map (mapRingHom ι))
  rw [conj ℂ ι] at h
  exact h.unique (by simp)

/-- Genuine meromorphic Laurent germ and a common finite extension of K
containing every one of its coefficients, with no bound on the pole order. -/
theorem arithmetic_at_every_cusp {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w)
    {h : ℕ} (hh : 0 < h) (a : ℕ → K) (coeff : Expansion h ((algebraMap K ℂ) ∘ a) f)
    (g : SL(2,ℤ)) :
    ∃ (Y : ℂ → ℂ) (u : LaurentSeries ℂ) (E : IntermediateField K ℂ),
      (∀ z : ℍ, f (g • z) = Y (Periodic.qParam (w g) z)) ∧
      (∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)) ∧ FiniteDimensional K E ∧
      ∀ n : ℤ, u.coeff n ∈ E := by
  obtain ⟨Y,mer,Yval⟩ := hf.2.2 g
  have val (z : ℍ) : f (g • z) = Y (Periodic.qParam (w g) z) := by
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using Yval z
  obtain ⟨b,V,analytic,fac⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp mer
  let u := PadicDisc.pack b (taylorAtZero V)
  have germ : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q) := by
    filter_upwards [self_mem_nhdsWithin,fac,PadicDisc.taylor_eval analytic] with q nq eqn taylor
    simpa only [eqn,sub_zero,smul_eq_mul] using PadicDisc.pack_eval (b := b) (show q ≠ 0 from nq) taylor
  obtain ⟨Q,monic,global⟩ := analytic_equation (algebraMap K ℂ) hw hf hh a coeff
  let j := jAtWidth K (w g) (hw g)
  let evalJ : K[X] →+* LaurentSeries K := eval₂RingHom HahnSeries.C j
  let P := Q.map evalJ
  have np : P ≠ 0 := (monic.map evalJ).ne_zero
  let ι := algebraMap K ℂ
  let m := LaurentEquation.change ι
  have compatible : m.comp evalJ = (eval₂RingHom HahnSeries.C (jAtWidth ℂ (w g) (hw g))).comp (mapRingHom ι) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,evalJ,m,Polynomial.coe_mapRingHom,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.map_C]
      exact LaurentEquation.change_C ι c
    · simp [evalJ,m,ι,j,change_j]
  have equation : P.eval₂ m u = 0 := by
    change (Q.map evalJ).eval₂ m u = 0
    rw [Polynomial.eval₂_map,compatible,← Polynomial.eval₂_map]
    apply LaurentEvaluation.eq_zero_of_zero_germ
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos),germ] with q hq small hu
    have hr : 0 < ((w g):ℝ) := by exact_mod_cast hw g
    let z := ofComplex (Periodic.invQParam (w g) q)
    have pos := Periodic.im_invQParam_pos_of_norm_lt_one hr (mem_ball_zero_iff.mp small) (show q ≠ 0 from hq)
    have eq : Periodic.qParam (w g) z = q := by
      simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hr.ne' (show q ≠ 0 from hq)
    have hJ := evaluate_j (hw g) z
    rw [eq] at hJ
    have zero := global (g • z)
    rw [analyticJ_invariant,val,eq] at zero
    change ((Q.map (mapRingHom ι)).map (evalRingHom (analyticJ z))).eval (Y q) = 0 at zero
    exact zero ▸ LaurentEvaluation.eval₂vars (show q ≠ 0 from hq) hJ hu (Q.map (mapRingHom ι))
  obtain ⟨E,dim,all⟩ := OggCES.CDT.AlgebraicBranch.common_laurent_field P np equation
  exact ⟨Y,u,E,val,germ,dim,all⟩

/-- One width and one finite coefficient extension simultaneously suffice
for the entire SL₂(ℤ) orbit. The choices are finite because left cosets
of the actual stabilizing group parametrize all the slash transforms. -/
theorem common_cusp_field {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w)
    {h : ℕ} (hh : 0 < h) (a : ℕ → K) (coeff : Expansion h ((algebraMap K ℂ) ∘ a) f) :
    ∃ (W : ℕ) (E : IntermediateField K ℂ), 0 < W ∧ FiniteDimensional K E ∧
      ∀ g : SL(2,ℤ), ∃ (Y : ℂ → ℂ) (u : LaurentSeries ℂ),
        (∀ z : ℍ, f (g • z) = Y (Periodic.qParam W z)) ∧
        (∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)) ∧ ∀ n : ℤ, u.coeff n ∈ E := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  let rep (c : SL(2,ℤ) ⧸ Γ) := c.out⁻¹
  let W := ∏ c : SL(2,ℤ) ⧸ Γ, w (rep c)
  have positive : 0 < W := Finset.prod_pos fun c _ ↦ hw (rep c)
  have same (g : SL(2,ℤ)) (z : ℍ) :
      f (rep (QuotientGroup.mk g⁻¹) • z) = f (g • z) := by
    simpa only [inv_inv,branch,rep] using branch_mk hf.2.1 g⁻¹ z
  have uniform : f ∈ weakForms Γ 0 (fun _ ↦ W) := by
    refine ⟨hf.1,hf.2.1,fun g ↦ ?_⟩
    let c : SL(2,ℤ) ⧸ Γ := QuotientGroup.mk g⁻¹
    have d : w (rep c) ∣ W := Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    have hg := (hf.2.2 (rep c)).of_dvd positive d
    have eqn : f ∣[(0:ℤ)] rep c = f ∣[(0:ℤ)] g := by
      ext z
      simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using same g z
    exact eqn ▸ hg
  choose Y u E val germ dim all using fun c : SL(2,ℤ) ⧸ Γ ↦
    arithmetic_at_every_cusp (fun _ ↦ positive) uniform hh a coeff (rep c)
  refine ⟨W,⨆ c, E c,positive,?_,fun g ↦ ?_⟩
  · have : ∀ c, FiniteDimensional K (E c) := dim
    infer_instance
  · let c : SL(2,ℤ) ⧸ Γ := QuotientGroup.mk g⁻¹
    exact ⟨Y c,u c,fun z ↦ (same g z).symm.trans (val c z),germ c,fun n ↦ le_iSup E c (all c n)⟩

end OggCES.J0.WeakOrbit
