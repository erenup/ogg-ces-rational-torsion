module

public import OggCES.ArithmeticCuspOrbit
public import OggCES.CongruenceTowerTranslation

/-! Arithmetic Fourier representatives of actual SL₂(ℤ)-translates.
Moving the cusp may introduce a finite principal part and extend the coefficient field. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open UpperHalfPlane ModularForm Function Filter TraceCongruence LaurentEvaluation PowerSeries
open scoped MatrixGroups Topology Manifold

/-- A convergent arithmetic Laurent germ in a positive cusp parameter supplies
the normalized representative used to define the Fourier tower. -/
theorem represents_of_arithmetic_laurent {w : ℕ} (hw : 0 < w) {f : ℍ → ℂ}
    (mer : MeromorphicInParameter w f) {Y : ℂ → ℂ} {u : LaurentSeries ℂ}
    (val : ∀ z : ℍ, f z = Y (Periodic.qParam w z))
    (ev : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q))
    (alg : ∀ i : ℤ, IsAlgebraic ℚ (u.coeff i)) : ∃ x : Laurent, Represents w f x := by
  obtain ⟨H,m,Hval⟩ := mer
  have mY : MeromorphicAt Y 0 := by
    apply (MeromorphicAt.meromorphicAt_congr (g := H) ?_).mpr m
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq hq
    have hr : 0 < (w:ℝ) := by exact_mod_cast hw
    let z := ofComplex (Periodic.invQParam w q)
    have pos := Periodic.im_invQParam_pos_of_norm_lt_one hr (mem_ball_zero_iff.mp hq) (show q ≠ 0 from nq)
    have eq : Periodic.qParam w z = q := by
      simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hr.ne' (show q ≠ 0 from nq)
    simpa only [eq] using (val z).symm.trans (Hval z)
  by_cases zero : meromorphicOrderAt Y 0 = ⊤
  · refine ⟨laurent 0 0 (taylorAtZero (fun _ ↦ 1)),Y,fun _ ↦ 1,0,0,val,analyticAt_const,rfl,?_,?_,rfl⟩
    · filter_upwards [meromorphicOrderAt_eq_top_iff.mp zero] with q eqn
      simpa using eqn
    · intro i
      rw [zero_mul]
      exact isAlgebraic_zero
  let t := (meromorphicOrderAt Y 0).untop₀
  obtain ⟨V,hV,nV,fac⟩ := (meromorphicOrderAt_ne_top_iff mY).mp zero
  let U := fun q ↦ V q / V 0
  have hU : AnalyticAt ℂ U 0 := hV.div analyticAt_const nV
  have valY : Y =ᶠ[𝓝[≠] 0] fun q ↦ q^t * V 0 * U q := by
    filter_upwards [fac] with q e
    simp only [sub_zero,smul_eq_mul] at e
    rw [e]
    dsimp only [U,t]
    field_simp
  let S := C (V 0) * taylorAtZero U
  have ser : u = PadicDisc.pack t S := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [ev,self_mem_nhdsWithin,valY,PadicDisc.taylor_eval hU] with q eu nq e tv
    have su : HasSum (fun i : ℕ ↦ S.coeff i * q^i) (V 0 * U q) := by
      simpa only [S,coeff_C_mul,mul_assoc] using tv.mul_left (V 0)
    have pp := PadicDisc.pack_eval (b := t) (show q ≠ 0 from nq) su
    simpa only [e,mul_assoc,sub_self] using eu.sub pp
  refine ⟨laurent t (V 0) (taylorAtZero U),Y,U,t,V 0,val,hU,div_self nV,valY,fun i ↦ ?_,rfl⟩
  simpa only [ser,PadicDisc.pack,HahnSeries.coeff_single_mul,add_sub_cancel_left,
    HahnSeries.ofPowerSeries_apply_coeff,one_mul,S,coeff_C_mul] using alg (t+i)

/-- A congruence weak modular function with an arithmetic expansion at
infinity has normalized Fourier representatives for all its slash translates. -/
theorem weak_slash_representative {K : Type*} [Field K] [NumberField K] [Algebra K ℂ]
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g)
    {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) (cong : f ∈ congruence 0)
    {h : ℕ} (hh : 0 < h) (a : ℕ → K) (coeff : Expansion h ((algebraMap K ℂ) ∘ a) f)
    (g : SL(2,ℤ)) : ∃ x : fieldAtWidth (w g), Represents (w g) (f ∣[(0:ℤ)] g) x.val := by
  obtain ⟨Y,u,E,val,ev,dim,mem⟩ := WeakOrbit.arithmetic_at_every_cusp hw hf hh a coeff g
  let _ : FiniteDimensional K E := dim
  let _ : FiniteDimensional ℚ E := Module.Finite.trans K E
  have alg (i : ℤ) : IsAlgebraic ℚ (u.coeff i) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨u.coeff i,mem i⟩ : E)).algHom E.val.toRingHom.toRatAlgHom
  obtain ⟨x,rep⟩ := represents_of_arithmetic_laurent (hw g) (hf.2.2 g)
    (fun z ↦ by simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using val z) ev alg
  have modf : IsCongruenceMeromorphicFunction f := ⟨cong,fun z ↦
    ((UpperHalfPlane.mdifferentiable_iff.mp hf.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt,fun g ↦ ⟨w g,hw g,hf.2.2 g⟩⟩
  exact ⟨⟨x,Subfield.subset_closure ⟨_,congruence_slash modf g,rep⟩⟩,rep⟩

/-- Analytic functions with a genuine arithmetic representative at each cusp.
Widths can vary, so the induced right slash action allows every denominator. -/
def ArithmeticOrbit := { f : ℍ → ℂ // ∀ g : SL(2,ℤ), ∃ w : ℕ+, ∃ x : fieldAtWidth w,
  Represents w (f ∣[(0:ℤ)] g) x.val }

instance : MulAction SL(2,ℤ) ArithmeticOrbit where
  smul g f := ⟨f.val ∣[(0:ℤ)] g⁻¹,fun t ↦ by simpa only [← SlashAction.slash_mul] using f.property (g⁻¹*t)⟩
  one_smul f := by
    apply Subtype.ext
    change f.val ∣[(0:ℤ)] ((1 : SL(2,ℤ))⁻¹) = f.val
    simp
  mul_smul g t f := by
    apply Subtype.ext
    change f.val ∣[(0:ℤ)] (g*t)⁻¹ = (f.val ∣[(0:ℤ)] t⁻¹) ∣[(0:ℤ)] g⁻¹
    rw [mul_inv_rev,SlashAction.slash_mul]

theorem weak_mem_arithmeticOrbit {K : Type*} [Field K] [NumberField K] [Algebra K ℂ]
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g)
    {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) (cong : f ∈ congruence 0)
    {h : ℕ} (hh : 0 < h) (a : ℕ → K) (coeff : Expansion h ((algebraMap K ℂ) ∘ a) f) :
    ∃ F : ArithmeticOrbit, F.val = f :=
  ⟨⟨f,fun g ↦ ⟨⟨w g,hw g⟩,weak_slash_representative hw hf cong hh a coeff g⟩⟩,rfl⟩

theorem arithmeticOrbit_tower (F : ArithmeticOrbit) (g : SL(2,ℤ)) :
    ∃ (w : ℕ+) (x : fieldAtWidth w), Represents w (g • F).val x.val ∧ embedAt w.property x.val ∈ tower := by
  obtain ⟨w,x,rep⟩ := F.property g⁻¹
  exact ⟨w,x,rep,mem_tower.mpr ⟨w,x.val,x.property,rfl⟩⟩

end OggCES.J0.CongruenceFourier
