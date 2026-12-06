import OggCES.GammaOneNormalizedCusp
import OggCES.GammaOneGlobalBranchBounds

/-! # Global denominator bounds for the actual meromorphic radicals at their cusp widths -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve OggCES.J0 CongruenceFourier PadicDisc OggCES.J1.Fourier PowerSeries
open Filter
open scoped Polynomial NumberField Topology

set_option backward.isDefEq.respectTransparency false

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]

theorem bounded_ordinary_cusp (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    (Cusp : CuspModel (towerEmbedding N f.val).val G)
    (R : CuspRoot ℓ ((towerRepresentative (towerEmbedding N f.val).val).f ∘ UpperHalfPlane.ofComplex))
    (zero : Fourier.pattern N ℓ (.ofMul f) = 0) (A : ℤ[X]) (an : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ BoundedGerm R.germ ℓ ((R.width:ℤ)*Cusp.b) (Cusp.c:ℂ)
      (expand R.width R.width_pos.ne' (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P))) := by
  let hn := (Fact.out : ℓ.Prime).pos
  let ι := Algebra.ofId ℚ ℂ
  let B := map (Rat.castHom ℚ) G
  have b0 : constantCoeff B = 1 := show Rat.castHom ℚ (constantCoeff G) = 1 by rw [hG.1,map_one]
  obtain ⟨S, s0, sp⟩ := normalized_root hn B b0
  obtain ⟨P,hp,ap,bound⟩ := global_ordinary_root f orders A an hG zero S s0 sp
  let D := fun q : ℂ ↦ Cusp.U (q^R.width)
  have hd : AnalyticAt ℂ D 0 := Cusp.analytic.comp_of_eq (f := fun q : ℂ ↦ q^R.width)
    (analyticAt_id.pow _) (by simp [R.width_pos.ne'])
  have d0 : D 0 = 1 := by simp [D,R.width_pos.ne',Cusp.normalized]
  have tay : map ι.toRingHom (expand R.width R.width_pos.ne' B) = taylorAtZero D := by
    rw [map_expand,show taylorAtZero D = _ from taylor_at_power Cusp.analytic R.width_pos.ne',Cusp.taylor]
    congr 1
  have h := bounded_germ_of_global_bound ι hn R.width_pos.ne' S B _ s0 sp R.meromorphic_germ hd d0
    ((R.width:ℤ)*Cusp.b) Cusp.c Cusp.nc tay (Cusp.ordinary_power R) bound
  have cast (I : PowerSeries ℤ) : map ι.toRingHom (map (Int.castRingHom ℚ) I) = map (Int.castRingHom ℂ) I := by
    ext; simp [ι]
  have lead : ι Cusp.c = (Cusp.c : ℂ) := by simpa only [Rat.cast_id] using map_ratCast ι Cusp.c
  refine ⟨P,hp,ap,?_⟩
  rw [← lead, ← cast (PoleClearing.integralClearingForm P)]
  exact h

omit [Fact ℓ.Prime] in
/-- A local unit factorization at every residue prime bounds the actual translated cusp germ. -/
theorem bounded_translated_cusp_of_factors (hn : 0 < ℓ) (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    (Cusp : CuspModel (towerEmbedding N f.val).val G) {r : ℕ} (hr : 0 < r)
    (R : CuspRoot ℓ ((towerRepresentative (rationalShift hr (towerEmbedding N f.val).val /
      (towerEmbedding N f.val).val)).f ∘ UpperHalfPlane.ofComplex))
    (factors : TranslationFactors N ℓ r hr.ne' f) (A : ℤ[X]) (an : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧
      let I := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
      BoundedGerm R.germ ℓ 0 (RationalTranslation.phase r ^ Cusp.b)
        (expand R.width R.width_pos.ne' (I * rescale (RationalTranslation.phase r) I)) := by
  let z := RationalTranslation.phase r
  have nz : z ≠ 0 := (RationalTranslation.phase_primitive hr).ne_zero hr.ne'
  obtain ⟨E,finite,_,ζ₀,hz₀⟩ := exists_phase_field 0 isAlgebraic_zero hr
  let _ : NumberField E := NumberField.mk
  let ζ : 𝓞 E := ζ₀
  have hz : E.val (ζ:E) = RationalTranslation.phase r := hz₀
  let ι := E.val
  let a : E := (ζ:E)^Cusp.b
  have lead : ι a = z^Cusp.b := by rw [show ι a = ι (ζ:E)^Cusp.b from map_zpow₀ ι _ _,hz]
  have na : a ≠ 0 := fun h ↦ zpow_ne_zero Cusp.b nz (lead ▸ h ▸ map_zero ι)
  have phase : ζ^r = 1 := by
    apply Subtype.val_injective
    apply ι.injective
    change ι ((ζ:E)^r) = ι 1
    rw [map_pow,hz,map_one]
    exact (RationalTranslation.phase_primitive hr).pow_eq_one
  let V := map (Rat.castHom E) G
  have v0 : constantCoeff V = 1 := show Rat.castHom E (constantCoeff G) = 1 by rw [hG.1,map_one]
  obtain ⟨b0,bv⟩ := translatedUnit_spec (ζ:E) V v0
  obtain ⟨S,s0,sp⟩ := normalized_root hn _ b0
  obtain ⟨P,pn,ap,bound⟩ := global_translated_root_of_factors hn f orders A an hG hr.ne' factors ζ phase S s0 (sp ▸ bv)
  let B := fun q : ℂ ↦ Cusp.U (z*q) / Cusp.U q
  have transU : AnalyticAt ℂ (fun q : ℂ ↦ Cusp.U (z*q)) 0 :=
    (show AnalyticAt ℂ Cusp.U (z*0) by simpa only [mul_zero] using Cusp.analytic).comp
      (f := fun q : ℂ ↦ z*q) (analyticAt_const.mul analyticAt_id)
  have hB : AnalyticAt ℂ B 0 := transU.div Cusp.analytic (Cusp.normalized ▸ one_ne_zero)
  let D := fun q : ℂ ↦ B (q^R.width)
  have hd : AnalyticAt ℂ D 0 := hB.comp_of_eq (f := fun q : ℂ ↦ q^R.width)
    (analyticAt_id.pow _) (by simp [R.width_pos.ne'])
  have d0 : D 0 = 1 := by simp [D,B,R.width_pos.ne',Cusp.normalized]
  have base : taylorAtZero Cusp.U = map ι.toRingHom V := by rw [Cusp.taylor]; ext j; simp [V,ι]
  have tB := taylor_at_phase_quotient ι (ζ := (ζ:E)) (show ι (ζ:E) ≠ 0 from hz ▸ nz)
    v0 Cusp.analytic Cusp.normalized base
  have tay : map ι.toRingHom (expand R.width R.width_pos.ne' (translatedUnit (ζ:E) V v0)) = taylorAtZero D := by
    rw [map_expand,show taylorAtZero D = _ from taylor_at_power hB R.width_pos.ne']
    congr 1
    exact tB.symm.trans (congrArg (fun t : ℂ ↦ taylorAtZero (fun q : ℂ ↦ Cusp.U (t*q) / Cusp.U q))
      (show ι (ζ:E) = z from hz))
  have nonzero : (towerEmbedding N f.val).val ≠ 0 :=
    (map_ne_zero ((slashFixed (CongruenceSubgroup.Gamma1 N)).subtype.comp (towerEmbedding N))).mpr f.ne_zero
  have rad : R.germ^ℓ =ᶠ[𝓝[≠] (0:ℂ)] fun q ↦ q^(0:ℤ) * ι a * D q := by
    simpa only [zpow_zero,one_mul,lead,D,B,z] using Cusp.translated_power hr nonzero R
  have h := bounded_germ_of_global_bound ι hn R.width_pos.ne' S _ _ s0 sp R.meromorphic_germ hd d0
    0 a na tay rad bound
  have cast (I : PowerSeries ℤ) : map ι.toRingHom (map (algebraMap (𝓞 E) E) (map (Int.castRingHom (𝓞 E)) I)) =
      map (Int.castRingHom ℂ) I := by ext; simp
  let I := PoleClearing.integralClearingForm P
  let F := map (Int.castRingHom (𝓞 E)) I
  have moved : map ι.toRingHom (map (algebraMap (𝓞 E) E) (rescale ζ F)) =
      rescale z (map (Int.castRingHom ℂ) I) := by
    rw [← rescale_map (algebraMap (𝓞 E) E) ζ F, ← rescale_map ι.toRingHom,
      show ι.toRingHom (algebraMap (𝓞 E) E ζ) = z from hz]
    exact congrArg (rescale z) (cast I)
  have series : map ι.toRingHom (map (algebraMap (𝓞 E) E) (F * rescale ζ F)) =
      map (Int.castRingHom ℂ) I * rescale z (map (Int.castRingHom ℂ) I) := by
    rw [map_mul,map_mul,moved,show map ι.toRingHom (map (algebraMap (𝓞 E) E) F) = _ from cast I]
  refine ⟨P,pn,ap,?_⟩
  change BoundedGerm R.germ ℓ 0 (z^Cusp.b)
    (expand R.width R.width_pos.ne' (map (Int.castRingHom ℂ) I * rescale z (map (Int.castRingHom ℂ) I)))
  rw [← lead,← series]
  exact h

/-- At its own cusp width, the cleared Laurent expansion of the chosen analytic
translation root lies in a number field and admits a single rational integer denominator. -/
theorem bounded_translated_cusp (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    (Cusp : CuspModel (towerEmbedding N f.val).val G) {r : ℕ} (hr : 0 < r)
    (R : CuspRoot ℓ ((towerRepresentative (rationalShift hr (towerEmbedding N f.val).val /
      (towerEmbedding N f.val).val)).f ∘ UpperHalfPlane.ofComplex))
    (supported : ∀ m > 0, ¬r ∣ m → Fourier.pattern N ℓ (.ofMul f) m = 0) (A : ℤ[X]) (an : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧
      let I := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
      BoundedGerm R.germ ℓ 0 (RationalTranslation.phase r ^ Cusp.b)
        (expand R.width R.width_pos.ne' (I * rescale (RationalTranslation.phase r) I)) := by
  exact bounded_translated_cusp_of_factors (Fact.out : ℓ.Prime).pos f orders hG Cusp hr R
    (translationFactors_of_pattern N ℓ r hr.ne' f supported) A an

end OggCES.J1.Cuspidal

