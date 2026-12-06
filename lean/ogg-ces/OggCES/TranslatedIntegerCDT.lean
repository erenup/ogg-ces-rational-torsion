import OggCES.ShiftedPairCDT

/-! Integer CDT on the actual translated radical after its cyclotomic trace
descent. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open Function Filter PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceFourier CongruenceSubgroup NumberField
open scoped Topology MatrixGroups Manifold NumberField Polynomial IntermediateField

def CuspRoot.inverse {n : ℕ} {F : ℂ → ℂ} (R : CuspRoot n F) : CuspRoot n F⁻¹ where
  root := R.root⁻¹
  normal := fun _ h ↦ (R.normal h).inv
  power z := by simpa only [inv_pow] using (R.power z).inv
  nonzero := by obtain ⟨z,hz⟩ := R.nonzero; exact ⟨z,inv_ne_zero hz⟩
  group := R.group
  finiteIndex := R.finiteIndex
  invariant g hg z := congrArg Inv.inv (R.invariant g hg z)
  cusps g := by
    obtain ⟨w,hw,V,hV,rep⟩ := R.cusps g
    refine ⟨w,hw,V⁻¹,hV.inv,fun z ↦ ?_⟩
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one,Pi.inv_apply] using congrArg Inv.inv (rep z)
  width := R.width
  width_pos := R.width_pos
  germ := R.germ⁻¹
  meromorphic_germ := R.meromorphic_germ.inv
  at_infinity z := congrArg Inv.inv (R.at_infinity z)

private theorem factor_cusp {n : ℕ} {F : ℂ → ℂ} (R : CuspRoot n F) {k : ℤ}
    (d : ModularForm 𝒮ℒ k) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H {z | 0 < z.im})
    (eH : ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*R.root) :
    let h := fun z : ℍ ↦ H z
    Periodic (h ∘ ofComplex) (R.width:ℝ) ∧
    cuspFunction R.width h =ᶠ[𝓝[≠] 0] cuspFunction R.width d * R.germ := by
  let h := fun z : ℍ ↦ H z
  have wr : (0:ℝ) < R.width := by exact_mod_cast R.width_pos
  have p₁ : Periodic (d ∘ ofComplex) (1:ℝ) := SlashInvariantFormClass.periodic_comp_ofComplex d (by simp)
  have per : Periodic (d ∘ ofComplex) (R.width:ℝ) := by simpa using p₁.nat_mul R.width
  have hd : AnalyticAt ℂ (cuspFunction R.width d) 0 := analyticAt_cuspFunction_zero wr per d.holo' (ModularFormClass.bdd_at_infty d)
  have hol : MDiff h := fun z ↦ (hH z z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z)
  have prod (z : ℍ) : h ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*((fun z : ℍ ↦ R.root z) ∘ ofComplex) := by
    filter_upwards [eH z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u e hu
    simpa only [h,Pi.mul_apply,Function.comp_apply,ofComplex_apply_of_im_pos hu] using e
  refine ⟨cleared_period R k per hol prod,cusp_of_interior hol R.width_pos (hd.meromorphicAt.mul R.meromorphic_germ) (fun z ↦ ?_)⟩
  filter_upwards [prod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u eqn hu
  let v : ℍ := ⟨u,hu⟩
  change h (ofComplex u) = cuspFunction R.width d (Periodic.qParam R.width u)*R.germ (Periodic.qParam R.width u)
  rw [← R.at_infinity v,show cuspFunction R.width d (Periodic.qParam R.width u) = d v from eq_cuspFunction v wr.ne' per]
  simpa [ofComplex_apply_of_im_pos hu] using eqn

private theorem rescale_expand {K : Type*} [Field K] (z : K) {w : ℕ} (hw : w ≠ 0) (P : PowerSeries K) :
    rescale z (expand w hw P) = expand w hw (rescale (z^w) P) := by
  ext i
  by_cases h : w ∣ i
  · obtain ⟨j,rfl⟩ := h
    simp [coeff_rescale,coeff_expand_mul,pow_mul]
  · simp [coeff_rescale,coeff_expand_of_not_dvd _ _ _ h]

private theorem phase_mul_power {w r : ℕ} (hw : 0 < w) (hr : 0 < r) :
    RationalTranslation.phase (w*r)^w = RationalTranslation.phase r := by
  simp only [RationalTranslation.phase,Periodic.qParam,Complex.ofReal_one,div_one,Complex.ofReal_inv,
    Complex.ofReal_natCast,Nat.cast_mul,Complex.ofReal_mul,← Complex.exp_nat_mul]
  congr 1
  have nw : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

private theorem orbit_bound {K : Type*} [Field K] [NumberField K] (ζ : K) {w : ℕ} (hw : w ≠ 0)
    (u : (PowerSeries ℚ)ˣ) (I : PowerSeries ℤ) (z : 𝓞 K) (hz : (z:K) = ζ^w)
    (M : ℕ) (W : PowerSeries (𝓞 K))
    (bound : let B := map (Int.castRingHom (𝓞 K)) I
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (B * rescale z B) *
        (rescale (z:K) (map (Rat.castHom K) u.val) * map (Rat.castHom K) u⁻¹.val))) :
    let I' := map (Int.castRingHom ℚ) I
    map (algebraMap _ K) (expand w hw W) = M •
      (rescale ζ (map (Rat.castHom K) (expand w hw (I'*u.val))) *
        map (Rat.castHom K) (expand w hw (I'*u⁻¹.val))) := by
  let A := map (Int.castRingHom K) I
  have q : map (Rat.castHom K) (map (Int.castRingHom ℚ) I) = A := by ext; simp [A]
  have o : map (algebraMap (𝓞 K) K) (map (Int.castRingHom (𝓞 K)) I) = A := by ext; simp [A]
  simp only [map_mul,← rescale_map,o,hz] at bound
  simp only [map_expand,rescale_expand,map_mul,q]
  rw [bound,map_nsmul]
  simp only [map_mul]
  ring

/-- Apply ordinary integer CDT to the coefficient conjugates of the actual
two-factor clearing. Here the single-root unit u may have unbounded
denominators; only its translated quotient is required to be bounded. -/
theorem congruence_cleared_quotient_of_criterion {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : 0 < r) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (supp : ∀ i > 0, ¬ r ∣ i → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) i = 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (u : (PowerSeries ℚ)ˣ) (u₀ : constantCoeff u.val = 1) (up : u.val^ℓ = G)
    {F : ℂ → ℂ} (R : CuspRoot ℓ F)
    {V : ℂ → ℂ} (hV : AnalyticAt ℂ V 0) (v₀ : V 0 = 1) (t : ℤ) (c : ℂ) (nc : c ≠ 0)
    (root : R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t*c*V q)
    (series : taylorAtZero V = map (Rat.castHom ℂ) (expand R.width R.width_pos.ne' u.val))
    (criteria : ∀ P : ℤ[X], IntegralTraceCriterion ((P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12))
    (applies : ∀ (P : ℤ[X]) (H J : ℂ → ℂ),
      AnalyticOnNhd ℂ H {z | 0<z.im} → AnalyticOnNhd ℂ J {z | 0<z.im} →
      (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) →
      (∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root⁻¹) →
      ∀ a : ℕ, shiftBy r a (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z) ∈ (criteria P).space)
    (P₀ : ℤ[X]) (p₀ : P₀ ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧ ∀ H J : ℂ → ℂ,
      AnalyticOnNhd ℂ H {z | 0 < z.im} → AnalyticOnNhd ℂ J {z | 0 < z.im} →
      (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) →
      (∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root⁻¹) →
      shiftBy r 1 (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z) ∈
        congruence ((P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12) := by
  let w := R.width
  have hw : 0 < w := R.width_pos
  let m := w*r
  have hm : 0 < m := Nat.mul_pos hw hr
  let _ : NeZero m := ⟨hm.ne'⟩
  let ξ := RationalTranslation.phase m
  let hξ := RationalTranslation.phase_primitive hm
  let E := IntermediateField.adjoin ℚ {ξ}
  let _ : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (hξ.isIntegral hm).tower_top
  let _ : NumberField E := NumberField.mk
  let _ : IsCyclotomicExtension {m} ℚ E := by
    change IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ξ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (show IsIntegral ℚ ξ from (hξ.isIntegral hm).tower_top).isAlgebraic]
    exact hξ.adjoin_isCyclotomicExtension ℚ
  let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {m} ℚ E
  let ζ : E := ⟨ξ,IntermediateField.mem_adjoin_simple_self ℚ ξ⟩
  have zi : IsIntegral ℤ ζ := (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom Subtype.val_injective).mp (hξ.isIntegral hm)
  let z : 𝓞 E := ⟨ζ^w,zi.pow _⟩
  have pr : z^r = 1 := by
    apply Subtype.val_injective
    apply E.val.injective
    change (ξ^w)^r = 1
    rw [← pow_mul]; exact hξ.pow_eq_one
  let inc := PowerSeries.map (Rat.castHom E)
  let U := inc u.val
  let U' := inc u⁻¹.val
  let Y := rescale (z:E) U * U'
  have one : U'*U = 1 := by rw [show U'*U = inc (u⁻¹.val*u.val) from (map_mul inc _ _).symm,show u⁻¹.val*u.val = 1 from u.inv_val,map_one]
  have zp : Y^ℓ * inc G = rescale (z:E) (inc G) := by
    rw [← up,map_pow]
    change (rescale (z:E) U * U')^ℓ * U^ℓ = rescale (z:E) (U^ℓ)
    rw [mul_pow,mul_assoc,← mul_pow,one,one_pow,mul_one,map_pow]
  have y₀ : constantCoeff Y = 1 := by
    have h : constantCoeff U = 1 := by change Rat.castHom E (constantCoeff u.val) = 1; rw [u₀,map_one]
    have h' := congrArg constantCoeff one
    rw [map_mul,h,mul_one,map_one] at h'
    change constantCoeff (rescale (z:E) U * U') = 1
    rw [map_mul,h',mul_one,← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,h]
  obtain ⟨v,H,_,h₀,eqn⟩ := EulerRoot.padic_factor_of_supported_pattern ℓ r hr.ne' _
    (Weierstrass.constant_unitPart (fourierUnit ℓ x nx)) (fun i hi ↦ supp (i+1) (Nat.succ_pos _) hi)
  obtain ⟨P,pn,pd,M,hM,W,bound⟩ := bounded_translated_branch hn.ne' x nx divisor P₀ p₀ G hG hr.ne' z pr Y y₀ zp ⟨v,H,h₀,eqn⟩
  refine ⟨P,pn,pd,fun H J hH hJ eH eJ ↦ ?_⟩
  let d := PoleClearing.clearingForm P
  let D := cuspFunction w d
  have dw : Periodic (d ∘ ofComplex) (w:ℝ) := by
    have p : Periodic (d ∘ ofComplex) (1:ℝ) := SlashInvariantFormClass.periodic_comp_ofComplex d (by simp)
    simpa using p.nat_mul w
  have da : AnalyticAt ℂ D 0 := analyticAt_cuspFunction_zero (by exact_mod_cast hw : (0:ℝ) < w) dw d.holo' (ModularFormClass.bdd_at_infty d)
  have ds := clearing_taylor_at_width P hw
  obtain ⟨ph,eh⟩ := factor_cusp R d hH eH
  obtain ⟨pj,ej⟩ := factor_cusp R.inverse d hJ eJ
  have vp : AnalyticAt ℂ V⁻¹ 0 := hV.inv (v₀ ▸ one_ne_zero)
  have iv : taylorAtZero V⁻¹ = map (Rat.castHom ℂ) (expand w hw.ne' u⁻¹.val) := by
    have near : (V⁻¹*V : ℂ → ℂ) =ᶠ[𝓝 0] 1 := by
      filter_upwards [hV.continuousAt.eventually_ne (v₀ ▸ one_ne_zero)] with q nq
      exact inv_mul_cancel₀ nq
    have eqn := taylorAtZero_congr near
    rw [taylorAtZero_mul vp hV,taylorAtZero_one] at eqn
    have nz : taylorAtZero V ≠ 0 := fun e ↦ (one_ne_zero : (1:PowerSeries ℂ) ≠ 0) (by simpa [e] using eqn.symm)
    apply mul_right_cancel₀ nz
    rw [eqn,series,← map_mul,← map_mul,show u⁻¹.val*u.val = 1 from u.inv_val,map_one,map_one]
  let I := PoleClearing.integralClearingForm P
  have ri : map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) I) = map (Int.castRingHom ℂ) I := by ext; simp
  apply shifted_pair_congruence_of_criterion E.val hw hr ζ rfl t nc ph pj (criteria P)
    (applies P H J hH hJ eH eJ)
    (weak_shifted_products hr R d hH hJ eH eJ) (da.mul hV) (da.mul vp)
    (U := expand w hw.ne' (map (Int.castRingHom ℚ) I * u.val))
    (V := expand w hw.ne' (map (Int.castRingHom ℚ) I * u⁻¹.val)) (M := M) (W := expand w hw.ne' W)
  · filter_upwards [eh,root] with q a b
    change _ = D q*R.germ q at a
    change _ = q^t*c*(D q*V q)
    rw [a,b]; ring
  · filter_upwards [ej,root] with q a b
    change cuspFunction w (fun z : ℍ ↦ J z) q = D q*(R.germ q)⁻¹ at a
    change _ = q^(-t)*c⁻¹*(D q*(V q)⁻¹)
    rw [a,b,mul_inv_rev,mul_inv_rev,zpow_neg]; ring
  · simp only [taylorAtZero_mul da hV,series,map_expand,map_mul,ri]
    exact congrArg (· * _) ds
  · simp only [taylorAtZero_mul da vp,iv,map_expand,map_mul,ri]
    exact congrArg (· * _) ds
  · exact hM
  · exact orbit_bound ζ hw.ne' u I z rfl M W bound

theorem congruence_cleared_quotient_of_integerCDT (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : 0 < r) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (supp : ∀ i > 0, ¬ r ∣ i → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) i = 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (u : (PowerSeries ℚ)ˣ) (u₀ : constantCoeff u.val = 1) (up : u.val^ℓ = G)
    {F : ℂ → ℂ} (R : CuspRoot ℓ F)
    {V : ℂ → ℂ} (hV : AnalyticAt ℂ V 0) (v₀ : V 0 = 1) (t : ℤ) (c : ℂ) (nc : c ≠ 0)
    (root : R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t*c*V q)
    (series : taylorAtZero V = map (Rat.castHom ℂ) (expand R.width R.width_pos.ne' u.val))
    (P₀ : ℤ[X]) (p₀ : P₀ ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧ ∀ H J : ℂ → ℂ,
      AnalyticOnNhd ℂ H {z | 0 < z.im} → AnalyticOnNhd ℂ J {z | 0 < z.im} →
      (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) →
      (∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root⁻¹) →
      shiftBy r 1 (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z) ∈
        congruence ((P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12) :=
  congruence_cleared_quotient_of_criterion hn hr x nx divisor supp G hG u u₀ up R hV v₀ t c nc root series
    (fun _ ↦ .ofIntegerCDT _ cdt) (fun _ _ _ _ _ _ _ _ ↦ trivial) P₀ p₀

private theorem shift_punctured (u : ℝ) (z : ℂ) :
    Tendsto (fun v : ℂ ↦ v+u) (𝓝[≠] z) (𝓝[≠] (z+u)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuousAt_id.add_const (u:ℂ)).continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with v nv
  exact fun e ↦ nv (add_right_cancel e)

/-- Return from the explicitly constructed conjugate family to any chosen
normal-form radical of the translated radicand. -/
private theorem cancel_quotient {n r : ℕ} (pos : 0 < n) (hr : 0 < r) {F : ℂ → ℂ}
    (R : CuspRoot n F) (T : CuspRoot n (LargePrime.quotientOfTranslate r F))
    {P : ℤ[X]} (pn : P ≠ 0) {H J : ℂ → ℂ}
    (eH : ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root)
    (eJ : ∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root⁻¹)
    (cong : shiftBy r 1 (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z) ∈ congruence ((P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12)) :
    IsCongruenceMeromorphicFunction fun z : ℍ ↦ T.root z := by
  let s := (r:ℝ)⁻¹
  let Q := (fun v : ℂ ↦ R.root (v+s)) / R.root
  let U : Set ℂ := {z | 0 < z.im}
  have shifted {v : ℂ} (hv : v ∈ U) : v+(s:ℂ) ∈ U := by
    change 0 < v.im at hv
    change 0 < (v+(s:ℂ)).im
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hv
  have mer : MeromorphicOn Q U := fun v hv ↦
    ((R.normal.meromorphicOn _ (shifted hv)).comp_analyticAt (g := fun u : ℂ ↦ u+s)
      (analyticAt_id.add analyticAt_const)).div (R.normal.meromorphicOn _ hv)
  let Q' := toMeromorphicNFOn Q U
  have agree (v : ℂ) (hv : v ∈ U) : Q' =ᶠ[𝓝[≠] v] Q := mer.toMeromorphicNFOn_eq_self_on_nhdsNE hv
  have powers : T.root^n =ᶠ[codiscreteWithin U] Q'^n := by
    apply (show (T.root ^ n =ᶠ[codiscreteWithin U] Q' ^ n) ↔
      ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, y ∈ U → (T.root ^ n) y = (Q' ^ n) y from by
        simp [EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE,
          Set.union_def, imp_iff_not_or, or_comm]).mpr
    intro v hv
    filter_upwards [T.power ⟨v,hv⟩,R.power ⟨v,hv⟩,(shift_punctured s v).eventually (R.power ⟨_,shifted hv⟩),agree v hv] with z et er es eq _
    change T.root z^n = (Q' z)^n
    change T.root z^n = F (z+(r:ℂ)⁻¹)/F z at et
    change R.root z^n = F z at er
    change R.root (z+s)^n = F (z+s) at es
    rw [eq]
    change _ = (R.root (z+s)/R.root z)^n
    rw [div_pow,es,er]
    simpa only [s,Complex.ofReal_inv,Complex.ofReal_natCast] using et
  obtain ⟨c,_,ec⟩ := meromorphic_roots_eq_up_to_scalar isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I,by simp⟩) T.normal
    (meromorphicNFOn_toMeromorphicNFOn Q U) pos powers
  let d := PoleClearing.clearingForm P
  let D := RationalTranslation.translatedProduct hr d d
  let G := c • (shiftBy r 1 (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z))
  have clear (v : ℍ) : G ∘ ofComplex =ᶠ[𝓝[≠] (v:ℂ)] (D ∘ ofComplex)*T.root := by
    filter_upwards [(shift_punctured s v).eventually (eH ⟨_,shifted v.im_pos⟩),eJ v,agree v v.im_pos,
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds v.im_pos)] with z eh ej eq hz
    let z' : ℍ := ⟨z,hz⟩
    let zt := s +ᵥ z'
    have co : (zt:ℂ) = z+s := by simp [zt,z',coe_vadd,add_comm]
    have st : ofComplex (z+s) = zt := by rw [← co,ofComplex_apply]
    have ot : ofComplex z = z' := ofComplex_apply_of_im_pos hz
    have er := ec hz
    change T.root z = c*Q' z at er
    rw [eq] at er
    change T.root z = c*(R.root (z+s)/R.root z) at er
    have dval (v : ℍ) : D v = d v*d (s+ᵥ v) := rfl
    change G (ofComplex z) = D (ofComplex z) * T.root z
    rw [dval]
    change c*(H ((((↑(1:ℕ):ℝ)/r)+ᵥ ofComplex z):ℍ)*J (ofComplex z)) =
      (d (ofComplex z)* d (s+ᵥ ofComplex z)) * T.root z
    rw [Nat.cast_one,one_div,ot,show ((s+ᵥ z'):ℍ) = zt from rfl,co,eh,ej,er]
    simp only [Pi.mul_apply,Function.comp_apply,Pi.inv_apply,st,ot]
    change c*((d zt*R.root (z+s))*(d z'*(R.root z)⁻¹)) = (d z'*d zt)*(c*(R.root (z+s)/R.root z))
    ring
  have dc : (D : ℍ → ℂ) ∈ congruence _ :=
    ⟨r^2,pow_pos hr 2,fun g hg ↦ D.slash_action_eq' _ ⟨g,hg,rfl⟩⟩
  refine ⟨RootCongruence.cancel_clearing T.normal D.holo' (translated_nonzero hr pn) dc
    ((congruence _).smul_mem c cong) clear,fun z ↦ ?_,T.cusps⟩
  apply (T.normal.meromorphicOn (z:ℂ) z.im_pos).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u hu
  simp [ofComplex_apply_of_im_pos hu]

/-- Integer Fourier criteria for the single clearing and the Galois traces
of all translated clearings of a root of a weight-zero congruence function. -/
structure RootFourierCriteria (ℓ : ℕ) where
  single : IntegralClearingCriterion
  traces (P : ℤ[X]) : IntegralTraceCriterion ((P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12)
  single_mem {F : ℂ→ℂ} (R : CuspRoot ℓ F) (base : (fun z : ℍ ↦ F z) ∈ congruence 0)
    (P : ℤ[X]) (H : ℂ→ℂ) : AnalyticOnNhd ℂ H {z | 0<z.im} →
    (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) →
    single.allows ((P.natDegree:ℤ)*12) (fun z : ℍ ↦ H z)
  shift_mem {r : ℕ} (hr : 0<r) {F : ℂ→ℂ} (R : CuspRoot ℓ F) (base : (fun z : ℍ ↦ F z) ∈ congruence 0)
    (P : ℤ[X]) (H J : ℂ→ℂ) : AnalyticOnNhd ℂ H {z | 0<z.im} → AnalyticOnNhd ℂ J {z | 0<z.im} →
    (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) →
    (∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root⁻¹) →
    ∀ a : ℕ, shiftBy r a (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z) ∈ (traces P).space

def RootFourierCriteria.ofIntegerCDT (ℓ : ℕ) (cdt : IntegerCDT) : RootFourierCriteria ℓ where
  single := .ofIntegerCDT cdt
  traces _ := .ofIntegerCDT _ cdt
  single_mem _ _ _ _ _ _ := trivial
  shift_mem _ _ _ _ _ _ _ _ _ _ _ _ := trivial

theorem plane_field_equations_of_criteria
    {N ℓ r : ℕ} [Fact ℓ.Prime] (crit : RootFourierCriteria ℓ) (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      (∃ A B : ℂ[X][X], ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.fieldEquation) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) → T.fieldEquation) := by
  let pos := (Fact.out : ℓ.Prime).pos
  obtain ⟨G,hG⟩ := exists_rational_expansion x.val nx
  obtain ⟨F,mer,atPoint,rRoot,tRoot,A,B,b,c,U,nc,hu,u₀,series,repr,cusp⟩ :=
    roots_and_rational_cusp hn x nx G hG ℓ r pos divisor
  let f := evaluateOnGammaZero hn A / evaluateOnGammaZero hn B
  have plain : (fun z : ℍ ↦ F z) = f := funext repr
  have trans : (fun z : ℍ ↦ LargePrime.quotientOfTranslate r F z) = RationalTranslation.translate r f / f := by
    funext z
    have eq : (((r:ℝ)⁻¹ +ᵥ z:ℍ):ℂ) = (z:ℂ)+(r:ℂ)⁻¹ := by simp [coe_vadd,add_comm]
    change F ((z:ℂ)+(r:ℂ)⁻¹) / F z = f ((r:ℝ)⁻¹ +ᵥ z) / f z
    rw [← eq,repr,repr]; rfl
  obtain ⟨modR,modT⟩ := ComplexFourier.plane_radicands_modular hn hr A B
  obtain ⟨z,rp,tp⟩ := regular_points hn hr repr nc hu u₀ cusp
  obtain ⟨R⟩ := root_with_width pos rRoot (plain ▸ modR) ⟨z,rp⟩
  obtain ⟨T⟩ := root_with_width pos tRoot (trans ▸ modT) ⟨z,tp⟩
  obtain ⟨S,t,d,V,s₀,sp,nz,da,hv,v₀,rv,tv⟩ := plain_cusp_series hn G hG.1 R nc hu u₀ series repr cusp
  refine ⟨F,mer,atPoint,⟨A,B,repr⟩,R,T,fun pattern ↦ single_equation_at_cusp_of_criterion crit.single hn x nx divisor pattern G hG mer atPoint R tRoot
    S s₀ sp t d nz da V hv v₀ rv tv (crit.single_mem R (plain ▸ modR.1)),fun supported ↦ ?_⟩
  have nn : FourierDivisor.function hn.ne' x ≠ 0 := fun e ↦ nx ((JFourier.asLaurent ℚ).injective
    ((congrArg Subtype.val e).trans (map_zero _).symm))
  obtain ⟨P₀,np,clr⟩ := two_holomorphic_factors hn pos _ nn F mer atPoint R
  obtain ⟨P,pn,pd,good⟩ := congruence_cleared_quotient_of_criterion hn hr x nx divisor supported G hG
    S s₀ sp R hv v₀ t d nz rv tv crit.traces (crit.shift_mem hr R (plain ▸ modR.1)) P₀ np
  obtain ⟨H,J,hH,hJ,eH,eJ⟩ := clr P pn pd
  have modular := cancel_quotient pos hr R T pn eH eJ (good H J hH hJ eH eJ)
  obtain ⟨_,_,_,bound⟩ := bounded_plane_quotient hn x nx divisor hG hr supported 1 one_ne_zero
    nc hu u₀ series repr cusp T.normal T.power T.width_pos T.meromorphic_germ T.at_infinity
  exact T.inField_equation (inField_of_congruence T bound modular)

/-- Both radical equations in the arithmetic congruence Fourier field using
integer CDT alone. The coefficient conjugates in the translated case are
the explicit weak modular forms at the cyclotomic rational translations. -/
theorem plane_field_equations_of_integerCDT
    (cdt : IntegerCDT)
    {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      (∃ A B : ℂ[X][X], ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.fieldEquation) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) → T.fieldEquation) :=
  plane_field_equations_of_criteria (.ofIntegerCDT ℓ cdt) hn hr x nx divisor

theorem field_equations_of_integerCDT
    (cdt : IntegerCDT)
    {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.fieldEquation) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) → T.fieldEquation) := by
  obtain ⟨F,mer,val,_,roots⟩ := plane_field_equations_of_integerCDT cdt hn hr x nx divisor
  exact ⟨F,mer,val,roots⟩

end OggCES.J0.PadicDisc
