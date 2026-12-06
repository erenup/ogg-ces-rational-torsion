import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.FiniteRootBounds
import OggCES.ComplexPoleBounds
import OggCES.LaurentGermCDT

/-! Apply the number-field unbounded-denominators theorem to the two genuinely
holomorphic cleared roots, and cancel the actual clearing modular forms. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open Filter Function PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceFourier CongruenceSubgroup
open scoped Topology Manifold MatrixGroups NumberField Polynomial

private theorem at_lift {F : ℍ → ℂ} (hf : MDiff F) (z : ℍ) : AnalyticAt ℂ (F ∘ ofComplex) (z:ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem qperiod {w : ℕ} (hw : 0 < w) (z : ℍ) :
    Periodic.qParam w ((w:ℝ)+ᵥ z : ℍ) = Periodic.qParam w z := by
  let c : ℂ := 2*Real.pi*Complex.I
  have nz : (w:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  change Complex.exp (c*((((w:ℝ)+ᵥz:ℍ):ℂ))/(w:ℝ)) = Complex.exp (c*z/(w:ℝ))
  rw [coe_vadd,mul_add,add_div,Complex.ofReal_natCast,mul_div_cancel_right₀ _ nz,Complex.exp_add]
  simp [c]

private theorem slash_shift (f : ℍ → ℂ) (k : ℤ) (w : ℕ) (z : ℍ) :
    ((f ∣[k] (ModularGroup.T^(w:ℤ))) z = f z) ↔ f ((w:ℝ) +ᵥ z) = f z := by
  rw [slash_action_eq'_iff,modular_T_zpow_smul,ModularGroup.coe_T_zpow]
  change (f (((w:ℤ):ℝ) +ᵥ z) = ((((0:ℤ):ℂ)*z + ((1:ℤ):ℂ)))^k * f z) ↔ _
  simp

theorem cleared_period {n : ℕ} {base : ℂ → ℂ} (R : CuspRoot n base) {F d : ℍ → ℂ}
    (k : ℤ) (df : Periodic (d ∘ ofComplex) (R.width:ℝ)) (hol : MDiff F)
    (prod : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*((fun w : ℍ ↦ R.root w) ∘ ofComplex)) :
    Periodic (F ∘ ofComplex) (R.width:ℝ) := by
  let g := ModularGroup.T^(R.width:ℤ)
  have dd : d ∣[k] g = d := by
    funext z
    apply (slash_shift _ _ _ _).mpr
    have h := df (z:ℂ)
    simpa only [comp_apply,ofComplex_apply,← coe_vadd,add_comm (z:ℂ)] using h
  have rr : (fun z : ℍ ↦ R.root z) ∣[(0:ℤ)] g = fun z : ℍ ↦ R.root z := by
    funext z
    apply (slash_shift _ _ _ _).mpr
    rw [R.at_infinity,R.at_infinity z,qperiod R.width_pos]
  apply OggCES.Compat.periodic_comp_ofComplex
  intro z
  have h := slash_product_germ (k := k) prod g z
  rw [dd,rr] at h
  have same := ((at_lift (hol.slash k (g : GL (Fin 2) ℝ)) z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (at_lift hol z).continuousAt).mp (h.trans (prod z).symm)
  apply (slash_shift F k _ _).mp
  rw [SL_slash]
  simpa only [comp_apply,ofComplex_apply,g] using same.eq_of_nhds

theorem cusp_of_interior {F : ℍ → ℂ} (hol : MDiff F) {w : ℕ} (hw : 0 < w)
    {A : ℂ → ℂ} (mer : MeromorphicAt A 0)
    (germ : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] A ∘ Periodic.qParam (w:ℝ)) :
    cuspFunction w F =ᶠ[𝓝[≠] 0] A := by
  have wr : (0:ℝ) < w := by exact_mod_cast hw
  have disc : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 := mem_nhdsWithin_of_mem_nhds
    (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  filter_upwards [self_mem_nhdsWithin,disc,mer.eventually_analyticAt] with q nq sq hq
  let v := Periodic.invQParam (w:ℝ) q
  let z : ℍ := ⟨v,Periodic.im_invQParam_pos_of_norm_lt_one wr sq nq⟩
  have qi : Periodic.qParam (w:ℝ) v = q := Periodic.qParam_right_inv wr.ne' nq
  have ha : AnalyticAt ℂ (A ∘ Periodic.qParam (w:ℝ)) v :=
    (qi ▸ hq).comp ((Periodic.differentiable_qParam : Differentiable ℂ (Periodic.qParam (w:ℝ))).analyticAt v)
  have e := (((at_lift hol z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ha.continuousAt).mp (germ z)).eq_of_nhds
  rw [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ nq]
  exact e.trans (congrArg A qi)

private theorem cleared_cdt (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {n : ℕ} {base : ℂ → ℂ} (R : CuspRoot n base) {m : ℕ} (hm : 0 < m) {k : ℤ}
    (d : ModularForm (Gamma m) k) (per : Periodic (d ∘ ofComplex) (1:ℝ)) (dn : ∃ z : ℍ, d z ≠ 0)
    {S : PowerSeries ℂ} (ds : taylorAtZero (cuspFunction R.width d) = S) {b : ℤ} {a : ℂ}
    (bound : BoundedGerm R.germ n b a S) {F : ℍ → ℂ} (hol : MDiff F)
    (prod : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*R.root) :
    IsCongruenceMeromorphicFunction fun z : ℍ ↦ R.root z := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have inv (g) (hg : g ∈ R.group) : (fun v : ℍ ↦ R.root v) ∣[(0:ℤ)] g = fun v : ℍ ↦ R.root v := by
    funext z
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using R.invariant g hg z
  have prod' (z : ℍ) : F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)]
        (d ∘ ofComplex) * ((fun v : ℍ ↦ R.root v) ∘ ofComplex) := by
    filter_upwards [prod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t e ht
    simpa [ofComplex_apply_of_im_pos ht] using e
  obtain ⟨periods,pp,wd⟩ := exists_weakForms_of_modularForm d
  have dc : (d : ℍ → ℂ) ∈ congruence k := ⟨m,hm,fun g hg ↦ d.slash_action_eq' _ ⟨g,hg,rfl⟩⟩
  obtain ⟨ff,periods',pp',wf⟩ := weakForms_of_cleared_germs R.finiteIndex hm inv
    (fun g hg ↦ d.slash_action_eq' _ ⟨g,hg,rfl⟩) R.cusps
    (fun g ↦ ⟨periods g,pp g,wd.2.2 g⟩) hol prod'
  have dp : Periodic (d ∘ ofComplex) (R.width:ℝ) := by simpa using per.nat_mul R.width
  let D := cuspFunction (R.width:ℝ) d
  have wr : 0 < (R.width:ℝ) := by exact_mod_cast R.width_pos
  have da : AnalyticAt ℂ D 0 := analyticAt_cuspFunction_zero wr dp d.holo' (ModularFormClass.bdd_at_infty d)
  have same := cusp_of_interior hol R.width_pos (da.meromorphicAt.mul R.meromorphic_germ) (fun z ↦ by
    filter_upwards [prod' z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u eqn hu
    let v : ℍ := ⟨u,hu⟩
    change F (ofComplex u) = D (Periodic.qParam R.width u) * R.germ (Periodic.qParam R.width u)
    rw [← R.at_infinity v,show D (Periodic.qParam R.width u) = d v from eq_cuspFunction v wr.ne' dp]
    simpa [ofComplex_apply_of_im_pos hu] using eqn)
  obtain ⟨t,c,U,_,_,ha,_,values,_,B⟩ := bound
  let H := (fun _ : ℂ ↦ c) * (D*U)
  have hH : AnalyticAt ℂ H 0 := analyticAt_const.mul (da.mul ha)
  have coef : ComplexBound (taylorAtZero H) := by
    simpa only [H,taylorAtZero_mul (analyticAt_const (v := c)) (da.mul ha),taylor_const,taylorAtZero_mul da ha,ds,D] using B
  have eg : cuspFunction R.width F =ᶠ[𝓝[≠] 0] fun q ↦ q^t * H q := by
    filter_upwards [same,values] with q e v
    change cuspFunction R.width F q = D q * R.germ q at e
    change _ = q^t * (c*(D q*U q))
    rw [e,v]; ring
  have cong := congruence_of_bounded_laurent cdt ff pp' wf R.width_pos (cleared_period R k dp hol prod') t H hH coef eg
  refine ⟨RootCongruence.cancel_clearing R.normal d.holo' dn dc cong prod,fun z ↦ ?_,R.cusps⟩
  apply (R.normal.meromorphicOn (z:ℂ) z.im_pos).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t ht
  simp [ofComplex_apply_of_im_pos ht]

/-- The chosen root is congruence meromorphic, and its own Laurent expansion
is an element of the arithmetic congruence Fourier field at the chosen width. -/
def CuspRoot.inField {n : ℕ} {f : ℂ → ℂ} (R : CuspRoot n f) : Prop :=
  IsCongruenceMeromorphicFunction (fun z : ℍ ↦ R.root z) ∧
    ∃ x : fieldAtWidth R.width, Represents R.width (fun z : ℍ ↦ R.root z) x.val

theorem inField_of_congruence {n : ℕ} {base : ℂ → ℂ} (R : CuspRoot n base)
    {b : ℤ} {a : ℂ} {S : PowerSeries ℂ} (bound : BoundedGerm R.germ n b a S)
    (cong : IsCongruenceMeromorphicFunction fun z : ℍ ↦ R.root z) : R.inField := by
  obtain ⟨t,c,U,_,_,hu,u₀,values,coeffs,_⟩ := bound
  let L := laurent t c (taylorAtZero U)
  have rep : Represents R.width (fun z : ℍ ↦ R.root z) L :=
    ⟨R.germ,U,t,c,R.at_infinity,hu,u₀,values,coeffs,rfl⟩
  exact ⟨cong,⟨L,Subfield.subset_closure ⟨_,cong,rep⟩⟩,rep⟩

private theorem nonzero_product {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (nf : ∃ z : ℍ, f z ≠ 0) (ng : ∃ z : ℍ, g z ≠ 0) : ∃ z : ℍ, (f*g) z ≠ 0 := by
  obtain ⟨z,nz⟩ := nf
  have nn : ∀ᶠ t in 𝓝[≠] (z:ℂ), (g ∘ ofComplex) t ≠ 0 := by
    by_contra! freq
    have hol : AnalyticOnNhd ℂ (g ∘ ofComplex) {t | 0 < t.im} := fun t ht ↦ at_lift hg ⟨t,ht⟩
    have zero := hol.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_im_gt 0).isPreconnected z.im_pos freq
    obtain ⟨v,hv⟩ := ng
    exact hv (by simpa using zero v.im_pos)
  have h := (at_lift hf z).continuousAt.eventually_ne (show (f ∘ ofComplex) z ≠ 0 by simpa using nz)
  obtain ⟨t,fa,ga⟩ := ((h.filter_mono nhdsWithin_le_nhds).and nn).exists
  exact ⟨ofComplex t,mul_ne_zero fa ga⟩

theorem translated_nonzero {r : ℕ} (hr : 0 < r) {P : ℤ[X]} (pn : P ≠ 0) :
    ∃ z : ℍ, RationalTranslation.translatedProduct hr (PoleClearing.clearingForm P) (PoleClearing.clearingForm P) z ≠ 0 := by
  let d := PoleClearing.clearingForm P
  let h := RationalTranslation.translatedModularForm (M := 1) one_pos hr d (fun t _ ↦ d.slash_action_eq' _ ⟨t,rfl⟩)
  have n := RootCongruence.clearingForm_nonzero pn
  apply nonzero_product d.holo' h.holo' n
  obtain ⟨z,nz⟩ := n
  let t : ℝ := (r:ℝ)⁻¹
  refine ⟨(-t)+ᵥz,?_⟩
  change d (t +ᵥ ((-t) +ᵥ z)) ≠ 0
  rwa [← add_vadd,add_neg_cancel,zero_vadd]

private theorem translated_period {r : ℕ} (hr : 0 < r) (P : ℤ[X]) :
    let d := PoleClearing.clearingForm P
    Periodic ((RationalTranslation.translatedProduct hr d d) ∘ ofComplex) (1:ℝ) := by
  let d := PoleClearing.clearingForm P
  have per (z : ℍ) : d ((1:ℝ) +ᵥ z) = d z := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods d z (by simp)
  apply OggCES.Compat.periodic_comp_ofComplex
  intro z
  change d ((1:ℝ)+ᵥz) * d ((r:ℝ)⁻¹ +ᵥ ((1:ℝ)+ᵥz)) = d z * d ((r:ℝ)⁻¹ +ᵥ z)
  rw [per,← add_vadd,add_comm _ 1,add_vadd,per]

/-- A clearing form which removes the interior poles and bounds the Fourier
coefficients puts the chosen meromorphic radical in the congruence field. -/
theorem CuspRoot.inField_of_clearing
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {n : ℕ} {F : ℂ → ℂ} (R : CuspRoot n F) (P : ℤ[X]) (pn : P ≠ 0) {b : ℤ} {a : ℂ}
    (bound : BoundedGerm R.germ n b a (expand R.width R.width_pos.ne'
      (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P))))
    (clear : ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ,
      H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex) * R.root) : R.inField := by
  obtain ⟨H,hh,prod⟩ := clear
  let d := RationalTranslation.fullFormAt (PoleClearing.clearingForm P) 1
  apply inField_of_congruence R bound
  apply cleared_cdt cdt R one_pos d (SlashInvariantFormClass.periodic_comp_ofComplex (PoleClearing.clearingForm P) (by simp))
    (RootCongruence.clearingForm_nonzero pn) (clearing_taylor_at_width P R.width_pos) bound
    (F := fun z : ℍ ↦ H z) (fun z ↦ (hh z z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z))
  intro z
  filter_upwards [prod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u eqn hu
  change H (ofComplex u) = ((PoleClearing.clearingForm P ∘ ofComplex)*R.root) u
  simpa only [ofComplex_apply_of_im_pos hu] using eqn

/-- The corresponding criterion for a radical cleared by a form and its translate. -/
theorem CuspRoot.inField_of_translated_clearing
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {n r : ℕ} (hr : 0 < r) {F : ℂ → ℂ} (T : CuspRoot n F) (P : ℤ[X]) (pn : P ≠ 0) {b : ℤ} {a : ℂ}
    (bound : let S := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
      BoundedGerm T.germ n b a (expand T.width T.width_pos.ne' (S * rescale (RationalTranslation.phase r) S)))
    (clear : let D := PoleClearing.clearingForm P ∘ ofComplex
      ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ,
        H =ᶠ[𝓝[≠] (z:ℂ)] (D * fun v : ℂ ↦ D (v+(r:ℂ)⁻¹)) * T.root) : T.inField := by
  obtain ⟨H,hh,prod⟩ := clear
  let d := RationalTranslation.translatedProduct hr (PoleClearing.clearingForm P) (PoleClearing.clearingForm P)
  apply inField_of_congruence T bound
  apply cleared_cdt cdt T (pow_pos hr 2) d (translated_period hr P) (translated_nonzero hr pn)
    (translated_clearing_taylor_at_width P hr T.width_pos) bound (F := fun z : ℍ ↦ H z)
    (fun z ↦ (hh z z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z))
  intro z
  filter_upwards [prod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u eqn hu
  have shifted : 0 < (u+(r:ℂ)⁻¹).im := by simpa [Complex.add_im,Complex.inv_im] using hu
  simp only [Pi.mul_apply,comp_apply,ofComplex_apply_of_im_pos hu,ofComplex_apply_of_im_pos shifted] at eqn ⊢
  exact eqn.trans (by
    change _ = (PoleClearing.clearingForm P ⟨u,hu⟩ *
      PoleClearing.clearingForm P ((r:ℝ)⁻¹ +ᵥ (⟨u,hu⟩:ℍ))) * T.root u
    congr 2
    apply congrArg (fun v : ℍ ↦ PoleClearing.clearingForm P v)
    apply UpperHalfPlane.ext
    simp [coe_vadd,add_comm])

/-- Given the number-field unbounded-denominators theorem, the ordinary
zero-pattern radical and the supported-pattern translated radical of the
specified rational modular function belong to the arithmetic congruence field. -/
theorem congruence_roots_of_rational_divisor
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.inField) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) → T.inField) := by
  obtain ⟨F,mer,repr,R,T,b,c,_,sing,trans⟩ := roots_with_bounded_coefficients hn hr x nx divisor
  have nn : FourierDivisor.function hn.ne' x ≠ 0 := fun h ↦ nx ((JFourier.asLaurent ℚ).injective
    ((congrArg Subtype.val h).trans (map_zero _).symm))
  obtain ⟨A,an,clear⟩ := ComplexFourier.holomorphic_root_clearings hn _ nn F mer repr
    (Fact.out : ℓ.Prime).pos R.root T.root R.normal.meromorphicOn T.normal.meromorphicOn R.power T.power
  refine ⟨F,mer,repr,R,T,fun e ↦ ?_,fun e ↦ ?_⟩
  · obtain ⟨P,pn,ap,bound⟩ := sing e A an
    exact R.inField_of_clearing cdt P pn bound (clear P pn ap).1
  · obtain ⟨P,pn,ap,bound⟩ := trans e A an
    exact T.inField_of_translated_clearing cdt hr P pn bound (clear P pn ap).2

/-- A Fourier representative for a meromorphic upper-half-plane function whose
assigned values at isolated zeros or poles may differ from its normal form. -/
def RepresentsGerms (w : ℕ) (f : ℂ → ℂ) (x : Laurent) : Prop :=
  ∃ h : ℍ → ℂ, Represents w h x ∧ ∀ z : ℍ, h ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f

private theorem power_represents {w : ℕ} {r : ℍ → ℂ} {x : Laurent} (rep : Represents w r x) (n : ℕ) :
    Represents w (r^n) (x^n) := by
  obtain ⟨Y,U,t,c,atCusp,hU,U₀,values,coeffs,hx⟩ := rep
  let E := algebraicClosure ℚ ℂ
  let A : PowerSeries E := mk fun j ↦ ⟨c * (taylorAtZero U).coeff j, mem_algebraicClosure_iff.mpr (coeffs j)⟩
  have series : map E.val.toRingHom A = C c * taylorAtZero U := by ext j; simp [A,coeff_C_mul]
  have spec : map E.val.toRingHom (A^n) = C (c^n) * taylorAtZero (U^n) := by
    rw [map_pow,series,mul_pow,map_pow,RootExpansion.taylorAtZero_pow hU]
  refine ⟨Y^n,U^n,(n:ℤ)*t,c^n,fun z ↦ congrArg (·^n) (atCusp z),hU.pow n,
    by simp [U₀],?_,fun j ↦ ?_,?_⟩
  · filter_upwards [values] with q hq
    change Y q ^ n = q ^ ((n:ℤ)*t) * c^n * U q^n
    rw [hq,mul_pow,mul_pow,← zpow_natCast (q^t),← zpow_mul,mul_comm t]
  · have eqn : E.val ((A^n).coeff j) = c^n * (taylorAtZero (U^n)).coeff j := by
      change E.val.toRingHom ((A^n).coeff j) = _
      simpa only [coeff_map,coeff_C_mul] using congrArg (coeff j) spec
    exact mem_algebraicClosure_iff.mp (eqn ▸ ((A^n).coeff j).property)
  · rw [hx,laurent_pow,RootExpansion.taylorAtZero_pow hU]

/-- At the same width, the n-th power in the arithmetic Fourier field is a
representative of the original radicand at every complex interior point. -/
def CuspRoot.fieldEquation {n : ℕ} {f : ℂ → ℂ} (R : CuspRoot n f) : Prop :=
  IsCongruenceMeromorphicFunction (fun z : ℍ ↦ R.root z) ∧
    ∃ X A : fieldAtWidth R.width, Represents R.width (fun z : ℍ ↦ R.root z) X.val ∧
      RepresentsGerms R.width f A.val ∧ X^n = A

theorem CuspRoot.inField_equation {n : ℕ} {f : ℂ → ℂ} (R : CuspRoot n f) (h : R.inField) : R.fieldEquation := by
  obtain ⟨modular,X,rep⟩ := h
  refine ⟨modular,X,X^n,rep,⟨(fun z : ℍ ↦ R.root z)^n,power_represents rep n,fun z ↦ ?_⟩,rfl⟩
  filter_upwards [R.power z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u e hu
  simpa [ofComplex_apply_of_im_pos hu] using e

/-- Both Kummer equations hold in the arithmetic congruence Fourier fields
at the respective widths of their chosen radicals. -/
theorem field_equations_of_rational_divisor
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.fieldEquation) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) → T.fieldEquation) := by
  obtain ⟨F,mer,repr,R,T,s,t⟩ := congruence_roots_of_rational_divisor cdt hn hr x nx divisor
  exact ⟨F,mer,repr,R,T,fun h ↦ R.inField_equation (s h),fun h ↦ T.inField_equation (t h)⟩

end OggCES.J0.PadicDisc

