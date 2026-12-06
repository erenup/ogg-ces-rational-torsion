module
public import OggCES.CDTIntegralWeights
public import OggCES.ResidueEisenstein
public import OggCES.HeckeGermBranches

/-! The full integer CDT assertion is equivalent to its weight-zero case. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.TraceCongruence
open UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup
open scoped MatrixGroups Manifold Topology

private theorem integral_expand {h m : ℕ} (hh : 0 < h) (hm : 0 < m) {a : ℕ → ℤ}
    {f : ℍ → ℂ} (ex : Expansion h (fun n ↦ (a n : ℂ)) f) :
    ∃ b : ℕ → ℤ, Expansion (h*m) (fun n ↦ (b n : ℂ)) f := by
  let B := expand m hm.ne' (PowerSeries.mk a)
  refine ⟨fun n ↦ B.coeff n, fun z ↦ ?_⟩
  have changeParam : Periodic.qParam (h*m:ℕ) (z:ℂ)^m = Periodic.qParam h z := by
    simp only [Periodic.qParam,← Complex.exp_natCast_mul,Complex.ofReal_natCast]
    congr 1
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hh.ne',Nat.cast_ne_zero.mpr hm.ne']
  have inj : Injective (m*·) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left hm e
  apply (inj.hasSum_iff (fun n hn ↦ ?_)).mp
  · change HasSum (fun n ↦ (B.coeff (m*n) : ℂ) * Periodic.qParam (h*m:ℕ) z ^ (m*n)) _
    simpa only [B,coeff_expand_mul,coeff_mk,pow_mul,changeParam] using ex z
  · dsimp only [B]
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨v,e⟩ ↦ hn ⟨v,e.symm⟩), Int.cast_zero,zero_mul]

private theorem lower_by_form {k l : ℤ} {N : ℕ} [NeZero N]
    (d : ModularForm (Gamma N) l) (dn : d ≠ 0) {w : ℕ} (hw : 0 < w) {c : ℕ → ℤ}
    (de : Expansion w (fun n ↦ (c n : ℂ)) d) (cdt : IntegerCDTAt (k+l)) : IntegerCDTAt k := by
  intro Γ fi v hv f hf h hh a ex
  obtain ⟨u,hu,hd⟩ := exists_weakForms_of_modularForm d
  let := fi
  obtain ⟨aa,he⟩ := integral_expand hh hw ex
  obtain ⟨bb,ee⟩ := integral_expand hw hh de
  rw [Nat.mul_comm w h] at ee
  have both := RationalTranslation.expansion_mul (Int.castRingHom ℂ) aa bb he ee
  obtain ⟨s,hs,fixed⟩ := cdt _ (inferInstance : (Γ ⊓ Gamma N).FiniteIndex) _
    (fun g ↦ Nat.mul_pos (hv g) (hu g)) _ (EtaWeight.weak_mul hv hu hf hd) _
    (Nat.mul_pos hh hw) _ both
  obtain ⟨z,hz⟩ : ∃ z : ℍ, d z ≠ 0 := by
    by_contra! zero
    exact dn (by ext t; exact zero t)
  have cont := ((UpperHalfPlane.mdifferentiable_iff.mp d.holo').analyticOnNhd
    isOpen_upperHalfPlaneSet (z:ℂ) z.im_pos).continuousAt
  have nonzero : ∀ᶠ x in 𝓝[≠] (z:ℂ), d (ofComplex x) ≠ 0 :=
    (cont.eventually_ne (by simpa using hz)).filter_mono nhdsWithin_le_nhds
  refine ⟨s*N,Nat.mul_pos hs (NeZero.pos N),?_⟩
  intro g hg
  have prod := fixed g (gamma_anti (dvd_mul_right s N) hg)
  rw [mul_slash_SL2, hd.2.1 g (gamma_anti (dvd_mul_left N s) hg)] at prod
  apply HeckeBranches.analytic_unique z (hf.1.slash k (g : GL (Fin 2) ℝ)) hf.1
  filter_upwards [nonzero] with x hx
  exact mul_right_cancel₀ hx (congrFun prod (ofComplex x))

private theorem lower_three (k : ℤ) (cdt : IntegerCDTAt (k+3)) : IntegerCDTAt k := by
  let d := ResidueEisenstein.normalized 3
  have period := SlashInvariantFormClass.periodic_comp_ofComplex d (show
    (3 : ℝ) ∈ (Gamma 3 : Subgroup (GL (Fin 2) ℝ)).strictPeriods from by
      rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)
  have ex := expansion_of_qExpansion (h:=3) (by decide) period d.holo' (ModularFormClass.bdd_at_infty d)
  apply lower_by_form d (ResidueEisenstein.normalized_ne_zero 3 (by decide)) (w := 3)
    (by decide) (c := ResidueEisenstein.coefficient 3) _ cdt
  have eqn (n : ℕ) : (qExpansion ((3:ℕ):ℝ) d).coeff n = (ResidueEisenstein.coefficient 3 n : ℂ) :=
    ResidueEisenstein.qExpansion_normalized 3 n
  simpa only [eqn] using ex

private theorem lower_four (k : ℤ) (cdt : IntegerCDTAt (k+4)) : IntegerCDTAt k := by
  let d : ModularForm (Gamma 1) 4 := ModularForm.mcast rfl E₄ Gamma_one_coe_eq_SL
  have dn : d ≠ 0 := fun h ↦ EisensteinSeries.E_ne_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩ ((ModularForm.mcast_eq_zero_iff ..).mp h)
  apply lower_by_form d dn (w := 1) one_pos (c := fun n ↦ IntegralFourier.e4.coeff n) _ cdt
  have ex := expansion_of_qExpansion (h:=1) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ (by simpa only [Nat.cast_one] using one_mem_strictPeriods_SL))
    (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty E₄)
  simpa only [d, ModularForm.coe_mcast, Nat.cast_one, IntegralFourier.qExpansion_e4,
    coeff_map, Int.coe_castRingHom] using ex

/-- A proof of the weight-zero integer-coefficient CDT assertion for finite-index
groups suffices for every integer weight, with no extra conjugation or multiplier premise. -/
theorem integerCDT_iff_weight_zero : IntegerCDT ↔ IntegerCDTAt 0 := by
  constructor
  · intro cdt Γ fi
    exact cdt Γ fi 0
  · intro zero
    apply integerCDT_iff_twelve_weights.mpr
    intro k hk small
    have step (j : ℤ) (n : ℕ) : IntegerCDTAt (j+7*n) → IntegerCDTAt j := by
      induction n generalizing j with
      | zero => simp
      | succ n ih =>
        intro h
        apply lower_three j
        apply lower_four (j+3)
        apply ih
        convert h using 1; push_cast; ring
    have period (t : ℤ) : IntegerCDTAt (12*t) :=
      integerCDTAt_shift_twelve _ (-t) (by simpa using zero)
    apply step k (5*k.toNat)
    have cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    convert period (3*k) using 1; push_cast; rw [cast]; ring

end OggCES.J0.TraceCongruence
