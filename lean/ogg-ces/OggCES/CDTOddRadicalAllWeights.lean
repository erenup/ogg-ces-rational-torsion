import OggCES.CDTOddRadicalWeights

/-! Integer-coefficient radical descent in any weight. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.TraceCongruence J0.CongruenceFourier UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup
open scoped MatrixGroups Manifold Topology

private theorem integral_expand {h m : ℕ} (hh : 0 < h) (hm : 0 < m) {a : ℕ → ℤ}
    {f : ℍ → ℂ} (ex : Expansion h (fun n ↦ (a n : ℂ)) f) :
    ∃ b : ℕ → ℤ, Expansion (h*m) (fun n ↦ (b n : ℂ)) f := by
  let B := PowerSeries.mk a
  let S := B.map (Int.castRingHom ℂ)
  have he : Expansion h (fun i ↦ S.coeff i) f := by simpa [S,B] using ex
  refine ⟨fun i ↦ (expand m hm.ne' B).coeff i,?_⟩
  simpa [S,← map_expand] using expansion_enlarge hh hm he

private theorem lower_by_form {ℓ : ℕ} {k l : ℤ} {N : ℕ} [NeZero N]
    (d : ModularForm (Gamma N) l) (dn : d ≠ 0) {w : ℕ} (hw : 0 < w) {c : ℕ → ℤ}
    (de : Expansion w (fun n ↦ (c n : ℂ)) d) (cdt : RadicalCDTAt ℓ (k+l)) : RadicalCDTAt ℓ k := by
  intro Γ fi v hv f hf h hh a ex rad
  obtain ⟨u,hu,hd⟩ := exists_weakForms_of_modularForm d
  let := fi
  obtain ⟨aa,he⟩ := integral_expand hh hw ex
  obtain ⟨bb,ee⟩ := integral_expand hw hh de
  rw [Nat.mul_comm w h] at ee
  have both := RationalTranslation.expansion_mul (Int.castRingHom ℂ) aa bb he ee
  have power : (f*(d : ℍ → ℂ))^ℓ ∈ congruence ((ℓ:ℤ)*(k+l)) := by
    rw [mul_pow,mul_add]
    exact mul_congruence rad (power_congruence (⟨N,NeZero.pos N,hd.2.1⟩ : (d:ℍ→ℂ)∈congruence l) ℓ)
  obtain ⟨s,hs,fixed⟩ := cdt _ (inferInstance : (Γ ⊓ Gamma N).FiniteIndex) _
    (fun g ↦ Nat.mul_pos (hv g) (hu g)) _ (EtaWeight.weak_mul hv hu hf hd) _
    (Nat.mul_pos hh hw) _ both power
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

private theorem lower_three {ℓ : ℕ} (k : ℤ) (cdt : RadicalCDTAt ℓ (k+3)) : RadicalCDTAt ℓ k := by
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

private theorem lower_four {ℓ : ℕ} (k : ℤ) (cdt : RadicalCDTAt ℓ (k+4)) : RadicalCDTAt ℓ k := by
  let d : ModularForm (Gamma 1) 4 := ModularForm.mcast rfl E₄ Gamma_one_coe_eq_SL
  have dn : d ≠ 0 := fun h ↦ EisensteinSeries.E_ne_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩ ((ModularForm.mcast_eq_zero_iff ..).mp h)
  apply lower_by_form d dn (w := 1) one_pos (c := fun n ↦ IntegralFourier.e4.coeff n) _ cdt
  have ex := expansion_of_qExpansion (h:=1) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ (by simpa only [Nat.cast_one] using one_mem_strictPeriods_SL))
    (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty E₄)
  simpa only [d, ModularForm.coe_mcast, Nat.cast_one, IntegralFourier.qExpansion_e4,
    coeff_map, Int.coe_castRingHom] using ex


theorem radicalCDTAt_all_weights {ℓ : ℕ} (zero : RadicalCDTAt ℓ 0) (k : ℤ) : RadicalCDTAt ℓ k := by
  let t := -(k/12)
  have id : k+12*t = k%12 := by dsimp [t]; omega
  apply radicalCDTAt_shift_twelve k t
  rw [id]
  let j := k%12
  have hj : 0≤j := Int.emod_nonneg _ (by decide)
  have step (i : ℤ) (r : ℕ) : RadicalCDTAt ℓ (i+7*r) → RadicalCDTAt ℓ i := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      intro h
      apply lower_three i
      apply lower_four (i+3)
      apply ih
      convert h using 1
      push_cast
      ring
  apply step j (5*j.toNat)
  have cast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  convert radicalCDTAt_multiple_twelve zero (3*j) using 1
  push_cast
  rw [cast]
  ring

end OggCES.CDT.WeakFields
