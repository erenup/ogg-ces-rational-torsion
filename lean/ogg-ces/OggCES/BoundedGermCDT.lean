import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.AnalyticBranchBounds
import OggCES.CongruenceFourierField

/-! Transferring bounded Laurent coefficients across the integral cusp order
and applying the number-field unbounded-denominators criterion. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries UpperHalfPlane Filter ModularForm TraceCongruence Function CongruenceFourier
open scoped Topology NumberField MatrixGroups Manifold

theorem ComplexBound.of_shift {A B : PowerSeries ℂ} (hB : ComplexBound B) (u v : ℕ)
    (shift : X^u * A = X^v * B) : ComplexBound A := by
  obtain ⟨E,finite,M,hM,W,hW⟩ := hB
  let i := E.val.toRingHom.comp (algebraMap (integralClosure ℤ E) E)
  have e : map i (X^v * W) = M • (X^u * A) := by rw [shift,map_mul,map_pow,map_X,hW]; simp only [nsmul_eq_mul]; ring
  refine ⟨E,finite,M,hM,mk (fun n ↦ coeff (n+u) (X^v * W)),?_⟩
  ext n
  simpa only [coeff_map,coeff_mk,map_nsmul,coeff_X_pow_mul] using congrArg (coeff (n+u)) e

theorem taylor_const (c : ℂ) : taylorAtZero (fun _ : ℂ ↦ c) = C c := by
  ext n
  cases n <;> simp [taylorAtZero,iteratedDeriv_const,coeff_C]

theorem taylor_id : taylorAtZero (id : ℂ → ℂ) = X := by
  ext n
  obtain _ | _ | n := n <;> simp [taylorAtZero,iteratedDeriv_id,coeff_X]

/-- A holomorphic cleared cusp germ absorbs even a negative order of the
chosen meromorphic root. -/
theorem BoundedGerm.taylor {Y D F : ℂ → ℂ} {ℓ : ℕ} {a : ℂ} {b : ℤ} {S : PowerSeries ℂ}
    (h : BoundedGerm Y ℓ b a S) (hd : AnalyticAt ℂ D 0) (ds : taylorAtZero D = S)
    (hf : AnalyticAt ℂ F 0) (prod : F =ᶠ[𝓝[≠] 0] D*Y) : ComplexBound (taylorAtZero F) := by
  obtain ⟨t,c,U,_,_,hu,_,ye,_,bound⟩ := h
  let u := (-t).toNat
  let v := t.toNat
  have germs : (id^u * F : ℂ → ℂ) =ᶠ[𝓝[≠] 0] id^v * ((fun _ ↦ c) * (D * U)) := by
    filter_upwards [prod,ye,self_mem_nhdsWithin] with q fq yq qn
    have add : (u : ℤ) + t = v := by dsimp [u,v]; omega
    have eqn : q^u * q^t = q^v := by rw [← zpow_natCast,← zpow_add₀ qn,add,zpow_natCast]
    change q^u * F q = q^v * (c*(D q*U q))
    rw [fq]
    change q^u * (D q * Y q) = _
    rw [yq,← eqn]
    ring
  have eqn := (((analyticAt_id.pow u).mul hf).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (((analyticAt_id.pow v).mul (analyticAt_const.mul (hd.mul hu))).meromorphicNFAt)).mp germs
  apply bound.of_shift u v
  have val := taylorAtZero_congr eqn
  rw [taylorAtZero_mul (analyticAt_id.pow u) hf,
    taylorAtZero_mul (analyticAt_id.pow v) (analyticAt_const.mul (hd.mul hu)),
    taylorAtZero_mul (analyticAt_const (v := c)) (hd.mul hu),
    taylorAtZero_mul hd hu, taylor_const, RootExpansion.taylorAtZero_pow analyticAt_id,
    RootExpansion.taylorAtZero_pow analyticAt_id, taylor_id, ds] at val
  exact val

/-- Any number-field proof of CDT consumes the one global denominator
directly. Analytic continuation from the cusp expansion is built into the
usual q-expansion theorem. -/
theorem congruence_of_bounded_taylor
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (modular : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (period : Periodic (F ∘ ofComplex) (w : ℝ)) (bdd : IsBoundedAtImInfty F)
    (bound : ComplexBound (taylorAtZero (cuspFunction w F))) :
    F ∈ congruence k := by
  obtain ⟨E,hE,M,hM,W,hW⟩ := bound
  let _ : NumberField E := NumberField.mk
  have qeq : taylorAtZero (cuspFunction w F) = qExpansion w F := by ext; simp [taylorAtZero,qExpansion_coeff]
  rw [qeq] at hW
  have expan := expansion_of_qExpansion hw period modular.1 bdd
  have he (n : ℕ) : E.val ((W.coeff n : E)) = (M : ℂ) * (qExpansion w F).coeff n := by
    have equality := congrArg (coeff n) hW
    rw [coeff_map, map_nsmul, nsmul_eq_mul] at equality
    exact equality
  have hg := cdt E Γ fi k periods pos ((M:ℂ) • F) ((weakForms Γ k periods).smul_mem (M:ℂ) modular)
    w hw (fun n ↦ W.coeff n) (fun z ↦ by
      change HasSum (fun n ↦ E.val ((W.coeff n : E)) * _) _
      simp_rw [he,mul_assoc]
      exact (expan z).mul_left (M:ℂ))
  have hn : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using (congruence k).smul_mem (M:ℂ)⁻¹ hg

/-- Any number-field proof of CDT consumes the one global denominator
directly. Analytic continuation from the cusp expansion is built into the
usual q-expansion theorem. -/
theorem congruence_of_bounded_germ
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (modular : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (period : Periodic (F ∘ ofComplex) (w : ℝ)) (bdd : IsBoundedAtImInfty F)
    {Y D : ℂ → ℂ} {ℓ : ℕ} {a : ℂ} {b : ℤ} {S : PowerSeries ℂ}
    (h : BoundedGerm Y ℓ b a S) (hd : AnalyticAt ℂ D 0) (ds : taylorAtZero D = S)
    (prod : cuspFunction w F =ᶠ[𝓝[≠] 0] D*Y) :
    F ∈ congruence k := by
  have han := analyticAt_cuspFunction_zero (by exact_mod_cast hw : 0 < (w:ℝ)) period modular.1 bdd
  exact congruence_of_bounded_taylor cdt fi pos modular hw period bdd (h.taylor hd ds han prod)

private theorem expanded_at_width {f : ℍ → ℂ} {S : PowerSeries ℂ}
    (ex : Expansion 1 (fun i ↦ S.coeff i) f) {w : ℕ} (hw : 0 < w) :
    Expansion w (fun i ↦ (expand w hw.ne' S).coeff i) f := by
  intro z
  have eqn : Periodic.qParam w (z : ℂ)^w = Periodic.qParam 1 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,Complex.ofReal_natCast,
      Complex.ofReal_one,div_one]
    congr 1
    have nn : (w:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
    field_simp
  let T (m : ℕ) := (expand w hw.ne' S).coeff m * Periodic.qParam w z ^ m
  change HasSum T _
  have inj : Function.Injective (w*·) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left hw e
  apply (inj.hasSum_iff (fun m hm ↦ ?_)).mp
  · change HasSum (fun n ↦ (expand w hw.ne' S).coeff (w*n) * Periodic.qParam w z ^ (w*n)) _
    simpa only [coeff_expand_mul,pow_mul,eqn,Nat.cast_one] using ex z
  · dsimp only [T]
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨n,e⟩ ↦ hm ⟨n,e.symm⟩),zero_mul]

private theorem taylor_cusp_of_expansion {D : ℍ → ℂ} {S : PowerSeries ℂ}
    {w : ℕ} (hw : 0 < w) (ex : Expansion 1 (fun i ↦ S.coeff i) D)
    (hd : AnalyticAt ℂ (cuspFunction w D) 0) :
    taylorAtZero (cuspFunction w D) = expand w hw.ne' S := by
  let _ : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id,fun _ _ h ↦ h⟩
  have e := expanded_at_width ex hw
  ext n
  have e' (z : ℍ) : HasSum (fun m ↦ (expand w hw.ne' S).coeff m • Periodic.qParam (w:ℝ) z ^ m) (D z) :=
    e z
  have he := UpperHalfPlane.qExpansion_coeff_unique (h := (w:ℝ)) (c := fun m ↦ (expand w hw.ne' S).coeff m)
    D (by exact_mod_cast hw) hd e' n
  exact (show _ = (qExpansion w D).coeff n by simp [qExpansion_coeff,taylorAtZero]).trans he.symm

private theorem clearing_expansion (P : Polynomial ℤ) :
    Expansion 1 (fun n ↦ (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)).coeff n)
      (PoleClearing.clearingForm P) := by
  let f := PoleClearing.clearingForm P
  rw [PoleClearing.integralClearingForm_qExpansion]
  simpa only [Nat.cast_one] using expansion_of_qExpansion (h := 1) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (by simp)) f.holo' (ModularFormClass.bdd_at_infty f)

/-- The exact width-w coefficient series of the actual clearing modular form. -/
theorem clearing_taylor_at_width (P : Polynomial ℤ) {w : ℕ} (hw : 0 < w) :
    taylorAtZero (cuspFunction w (PoleClearing.clearingForm P)) =
      expand w hw.ne' (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)) := by
  let f := PoleClearing.clearingForm P
  apply taylor_cusp_of_expansion hw (clearing_expansion P)
  have period : Periodic (f ∘ ofComplex) 1 := SlashInvariantFormClass.periodic_comp_ofComplex f (by simp)
  exact analyticAt_cuspFunction_zero (by exact_mod_cast hw) (by simpa using period.nat_mul w) f.holo'
    (ModularFormClass.bdd_at_infty f)

/-- The product of the clearing form and its actual rational translate has
the cyclotomic rescaling in every positive width. -/
theorem translated_clearing_taylor_at_width (P : Polynomial ℤ) {r w : ℕ} (hr : 0 < r) (hw : 0 < w) :
    let S := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
    taylorAtZero (cuspFunction w (RationalTranslation.translatedProduct hr
      (PoleClearing.clearingForm P) (PoleClearing.clearingForm P))) =
      expand w hw.ne' (S * rescale (RationalTranslation.phase r) S) := by
  let S := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
  let f := PoleClearing.clearingForm P
  have first := clearing_expansion P
  have second : Expansion 1 (fun n ↦ (rescale (RationalTranslation.phase r) S).coeff n)
      (RationalTranslation.translate r f) := by
    simpa only [coeff_rescale,RationalTranslation.phase,Nat.cast_one,mul_comm] using
      RationalTranslation.expansion_translate (r := r) first
  let T := RationalTranslation.translatedProduct hr f f
  let _ : NeZero (r^2) := ⟨pow_ne_zero _ hr.ne'⟩
  have per (z : ℍ) : f ((1:ℝ) +ᵥ z) = f z :=
    SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f z (by simp)
  have perT : Periodic (T ∘ ofComplex) (1 : ℝ) := OggCES.Compat.periodic_comp_ofComplex fun z ↦ by
    change f ((1:ℝ) +ᵥ z) * f ((r:ℝ)⁻¹ +ᵥ ((1:ℝ) +ᵥ z)) = f z * f ((r:ℝ)⁻¹ +ᵥ z)
    rw [per,← add_vadd,add_comm _ 1,add_vadd,per]
  have hd := analyticAt_cuspFunction_zero (by exact_mod_cast hw : 0 < (w:ℝ))
    (show Periodic (T ∘ ofComplex) (w:ℝ) by simpa using perT.nat_mul w) T.holo' (ModularFormClass.bdd_at_infty T)
  apply taylor_cusp_of_expansion hw _ hd
  have ee := RationalTranslation.expansion_mul (RingHom.id ℂ) (fun n ↦ S.coeff n)
    (fun n ↦ (rescale (RationalTranslation.phase r) S).coeff n) first second
  change Expansion 1 (fun n ↦ (S * rescale (RationalTranslation.phase r) S).coeff n)
    ((f : ℍ → ℂ) * RationalTranslation.translate r f)
  simpa only [coeff_mul,RingHom.id_apply] using ee

end OggCES.J0.PadicDisc
