/-
SPDX-License-Identifier: Apache-2.0
The two affine cases adapt the fibre comparison of the FLT dependency pinned in lakefile.toml,
commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
-/
import OggCES.GammaOneGeometricChartCentres
import OggCES.GammaOneGoodFibrePoints
import Theorems.Thm_ModularCurve_exists_fibreCurveModels_twoChartIntegralModel_qExpFunctionFieldC_isPlaceReductionQExpModL_of_not_dvd

/-! # Fourier specialization on the chosen geometric fibre of the integral X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve
open NeronModelInfra GoodReductionJacobian CongruenceSubgroup IsLocalRing OggCES.J1.Cuspidal TwoChartIntegralModel
open P2MW.S_ModularCurve_exists_fibreCurveModels_twoChartIntegralModel_qExpFunctionFieldC_isPlaceReductionQExpModL_of_not_dvd.ModularCurve.FibreCurveModelsGlue
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad
open scoped MatrixGroups
set_option quotPrecheck false
local prefix:max "↧" => CommRingCat.of
local notation "Cbar" => AlgebraicClosure ℚ

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 700000 in
/-- Agreement of the two chart centres glues the generic and special place maps. -/
private theorem compatible_special_fibre (M : ℕ) [NeZero M] (Γ : Subgroup SL(2,ℤ))
    (hΓ₁ : Gamma1 M ≤ Γ) (hΓ₀ : Γ ≤ Gamma0 M) (p : ℕ) [Fact p.Prime] (hpM : ¬ p ∣ M)
    (j : ↥(qExpFunctionFieldC ℚ Γ)) [Fact (j ≠ 0)] (hj : (j : LaurentSeries ℚ) = jqModC ℚ)
    (A : ValuationSubring Cbar) (hA : A.LiesOverPrime p) [IsAlgClosed (ResidueField A)]
    (Mη : CurveModel Cbar ↥(laurentBaseChange Cbar (qExpFunctionFieldC ℚ Γ)))
    (eη : Mη.C ⟶ pullback (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt p) Cbar))))
    (hcFin : ∀ (x : {q : Spec ↧Cbar ⟶ Mη.C // q ≫ Mη.toBase = 𝟙 _})
      (β : ↥(chartAlgFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) →+* Cbar),
      x.1 ≫ eη ≫ pullback.fst (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt p) Cbar))) = Spec.map (CommRingCat.ofHom β) ≫
        ιFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j →
      ∀ b : ↥(chartAlgFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j),
        rationalFunctionHom (qExpFunctionFieldC ℚ Γ) (b : ↥(qExpFunctionFieldC ℚ Γ)) -
          algebraMap Cbar ↥(laurentBaseChange Cbar (qExpFunctionFieldC ℚ Γ)) (β b) ∈
            (Mη.pointEquivPlace x).toValuationSubring.nonunits)
    (hcInf : ∀ (x : {q : Spec ↧Cbar ⟶ Mη.C // q ≫ Mη.toBase = 𝟙 _})
      (β : ↥(chartAlgInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) →+* Cbar),
      x.1 ≫ eη ≫ pullback.fst (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt p) Cbar))) = Spec.map (CommRingCat.ofHom β) ≫
        ιInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j →
      ∀ b : ↥(chartAlgInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j),
        rationalFunctionHom (qExpFunctionFieldC ℚ Γ) (b : ↥(qExpFunctionFieldC ℚ Γ)) -
          algebraMap Cbar ↥(laurentBaseChange Cbar (qExpFunctionFieldC ℚ Γ)) (β b) ∈
            (Mη.pointEquivPlace x).toValuationSubring.nonunits) :
    ∃ (ρ : ↥(GaloisRep.ratLocalizedAt p) →+* ↥A) (_ : A.subtype.comp ρ = algebraMap ↥(GaloisRep.ratLocalizedAt p) Cbar)
      (S : CurveModel (ResidueField A) ↥(qExpFunctionFieldC (ResidueField A) Γ))
      (e₀ : S.C ⟶ pullback (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom ((residue A).comp ρ)))) (_ : IsIso e₀) (_ : e₀ ≫ pullback.snd (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) = S.toBase)
      (red : Place Cbar ↥(laurentBaseChange Cbar (qExpFunctionFieldC ℚ Γ)) →
        Place (ResidueField A) ↥(qExpFunctionFieldC (ResidueField A) Γ)),
      IsPlaceReductionQExpModL A Γ red ∧
      ∀ (xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j))
        (x : {q : Spec ↧Cbar ⟶ Mη.C // q ≫ Mη.toBase = 𝟙 _})
        (y : {q : Spec ↧(ResidueField A) ⟶ S.C // q ≫ S.toBase = 𝟙 _}),
        x.1 ≫ eη ≫ pullback.fst (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt p) Cbar))) = Spec.map (CommRingCat.ofHom A.subtype) ≫ xA.1 →
        y.1 ≫ e₀ ≫ pullback.fst (TwoChartIntegralModel.toBase ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) = Spec.map (CommRingCat.ofHom (residue A)) ≫ xA.1 →
        S.pointEquivPlace y = red (Mη.pointEquivPlace x) := by
  classical
  obtain ⟨ρ, hρ, Ms, es, hes_iso, hes, πFin, πInf, hS⟩ :=
    ModularCurve.exists_curveModel_specialFibreIso_twoChartIntegralModel_qExpFunctionFieldC_chartCentre_of_not_dvd
      M Γ hΓ₁ hΓ₀ p hpM j hj
  obtain ⟨hyFin, hyInf, hpins⟩ := hS A hA
  obtain ⟨hpFin, hpInf⟩ := hpins

  obtain ⟨r, hr, hvFin, hvInf⟩ :=
    ModularCurve.exists_isPlaceReductionQExpModL_chartCentre_of_not_dvd M Γ hΓ₁ hΓ₀ p hpM j hj A hA
  refine ⟨ρ A hA,hρ A hA,Ms A hA,es A hA,hes_iso A hA,hes A hA,r,hr,?_⟩
  intro xA x y hx hy
  have := hes_iso A hA

  obtain ⟨P, hPx⟩ : ∃ P, Mη.pointEquivPlace x = P :=
    ⟨_, rfl⟩
  rw [hPx]

  have hj0 : ((j : ↥(qExpFunctionFieldC ℚ Γ)) : LaurentSeries ℚ) ≠ 0 := fun h =>
    (Fact.out : j ≠ 0) (by exact_mod_cast h)
  have hπj : (πInf A hA (jInvChartInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) :
        ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) *
      πFin A hA (jChartFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) = 1 := by
    obtain ⟨y₁, h₁, h₁'⟩ := hyInf (jInvChartInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j)
    obtain ⟨y₂, h₂, h₂'⟩ := hyFin (jChartFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j)
    have hprod : coeffMap A.subtype (y₁ * y₂) = 1 := by
      rw [map_mul, h₁, h₂, coe_jInvChartInf, coe_jChartFin, IntermediateField.coe_inv, map_inv₀,
        inv_mul_cancel₀ ((map_ne_zero _).mpr hj0)]
    have h12 : y₁ * y₂ = 1 :=
      ModularCurve.coeffMap_injective (f := A.subtype) Subtype.val_injective (by rw [hprod, map_one])
    apply Subtype.ext
    rw [MulMemClass.coe_mul, OneMemClass.coe_one, h₁', h₂', ← map_mul, h12, map_one]
  have hπFin0 : (πFin A hA (jChartFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) :
      ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) ≠ 0 := right_ne_zero_of_mul_eq_one hπj
  have hπInf0 : (πInf A hA (jInvChartInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) :
      ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) ≠ 0 := left_ne_zero_of_mul_eq_one hπj
  have hπInf_eq : (πInf A hA (jInvChartInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) :
      ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) =
      (πFin A hA (jChartFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j))⁻¹ :=
    eq_inv_of_mul_eq_one_left hπj
  have hπFin_eq : (πFin A hA (jChartFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j) :
      ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) =
      (πInf A hA (jInvChartInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j))⁻¹ :=
    eq_inv_of_mul_eq_one_right hπj

  have hpt : ∀ y' : {q : Spec (CommRingCat.of (ResidueField ↥A)) ⟶ (Ms A hA).C //
        q ≫ (Ms A hA).toBase = 𝟙 _},
      y'.1 ≫ es A hA ≫ pullback.fst _ _ = y.1 ≫ es A hA ≫ pullback.fst _ _ → y' = y := by
    intro y' h
    apply Subtype.ext
    rw [← cancel_mono (es A hA)]
    apply pullback.hom_ext
    · simpa only [Category.assoc] using h
    · simp only [Category.assoc, hes]
      rw [y'.2, y.2]

  have hκ0 : ∀ c : ResidueField ↥A, c ∈ maximalIdeal (ResidueField ↥A) → c = 0 := by
    intro c hc
    by_contra hne
    exact ((IsLocalRing.mem_maximalIdeal _).mp hc) (isUnit_iff_ne_zero.mpr hne)

  obtain ⟨y', hy'⟩ := (Ms A hA).pointEquivPlace.surjective (r P)
  rw [← hy']

  rcases exists_chart_factorisation xA.1 with ⟨βA, hβA⟩ | ⟨βA, hβA⟩
  ·
    have hxc : x.1 ≫ eη ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (A.subtype.comp βA)) ≫
          ιFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j := by
      rw [hx, hβA, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hP := hcFin x (A.subtype.comp βA) hxc
    rw [hPx] at hP
    have hyc : y.1 ≫ es A hA ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom ((residue ↥A).comp βA)) ≫
          ιFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j := by
      rw [hy, hβA, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hRP : ∀ b : ↥(chartAlgFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j),
        (πFin A hA b : ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) -
            algebraMap (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)
              (residue ↥A (βA b)) ∈ (r P).toValuationSubring.nonunits := by
      intro b
      obtain ⟨yb, h1, h2⟩ := hyFin b
      exact hvFin P βA (fun b' => hP b') b yb (πFin A hA b) h1 h2
    congr 1
    rcases exists_chart_factorisation_fin (y'.1 ≫ es A hA ≫ pullback.fst _ _) with
      ⟨β'', hβ''⟩ | ⟨β'', hβ'', hβ''j⟩
    ·
      have hQ' := hpFin y' β'' hβ''
      rw [hy'] at hQ'
      have hββ : β'' = (residue ↥A).comp βA :=
        RingHom.ext fun b => const_eq_of_sub_mem_nonunits (r P) (hQ' b) (hRP b)
      exact (hpt y' (by rw [hβ'', hββ, ← hyc])).symm
    ·
      exfalso
      have hQ' := hpInf y' β'' hβ'' (jInvChartInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j)
      rw [hy', hκ0 _ hβ''j, map_zero, sub_zero, hπInf_eq] at hQ'
      exact false_of_mem_of_inv_mem_nonunits hπFin0
        (mem_of_sub_algebraMap_mem_nonunits (r P) (hRP _)) hQ'
  ·
    have hxc : x.1 ≫ eη ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (A.subtype.comp βA)) ≫
          ιInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j := by
      rw [hx, hβA, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hP := hcInf x (A.subtype.comp βA) hxc
    rw [hPx] at hP
    have hyc : y.1 ≫ es A hA ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom ((residue ↥A).comp βA)) ≫
          ιInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j := by
      rw [hy, hβA, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hRP : ∀ b : ↥(chartAlgInf ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j),
        (πInf A hA b : ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)) -
            algebraMap (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) Γ)
              (residue ↥A (βA b)) ∈ (r P).toValuationSubring.nonunits := by
      intro b
      obtain ⟨yb, h1, h2⟩ := hyInf b
      exact hvInf P βA (fun b' => hP b') b yb (πInf A hA b) h1 h2
    congr 1
    rcases exists_chart_factorisation_inf (y'.1 ≫ es A hA ≫ pullback.fst _ _) with
      ⟨β'', hβ''⟩ | ⟨β'', hβ'', hβ''j⟩
    · have hQ' := hpInf y' β'' hβ''
      rw [hy'] at hQ'
      have hββ : β'' = (residue ↥A).comp βA :=
        RingHom.ext fun b => const_eq_of_sub_mem_nonunits (r P) (hQ' b) (hRP b)
      exact (hpt y' (by rw [hβ'', hββ, ← hyc])).symm
    · exfalso
      have hQ' := hpFin y' β'' hβ'' (jChartFin ↥(GaloisRep.ratLocalizedAt p) ↥(qExpFunctionFieldC ℚ Γ) j)
      rw [hy', hκ0 _ hβ''j, map_zero, sub_zero, hπFin_eq] at hQ'
      exact false_of_mem_of_inv_mem_nonunits hπInf0
        (mem_of_sub_algebraMap_mem_nonunits (r P) (hRP _)) hQ'

variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "Fbar" => ↥(x1FunctionFieldBar N)
local notation "jone" => rationalCoordinate N
local notation "Rloc" => ↥(GaloisRep.ratLocalizedAt r)
local notation "tgen" => JZeroNeronObjectAtP.genPt r
local notation "mcurve" => integralCurveMap N r
local instance : Fact (jone ≠ 0) := ⟨rational_coordinate_ne_zero N⟩
variable (good : ¬ r ∣ N) (A : ValuationSubring Cbar) (lies : A.LiesOverPrime r)
local notation "Fs" => ↥(qExpFunctionFieldC (ResidueField A) (Gamma1 N))

/-- The chart marking of X₁(N) determines its special fibre and the canonical Fourier place map. -/
theorem exists_special_fibre_for_charts (M : CurveModel Cbar Fbar) (e : M.C ⟶ pullback mcurve tgen)
    (hcFin : HasFourierChartCentre M (e ≫ pullback.fst _ _) (ιFin Rloc ↥(x1FunctionField N) jone) (algebraMap (chartAlgFin Rloc ↥(x1FunctionField N) jone) ↥(x1FunctionField N)))
    (hcInf : HasFourierChartCentre M (e ≫ pullback.fst _ _) (ιInf Rloc ↥(x1FunctionField N) jone) (algebraMap (chartAlgInf Rloc ↥(x1FunctionField N) jone) ↥(x1FunctionField N))) :
    ∃ (ρ : Rloc →+* ↥A) (_ : A.subtype.comp ρ = algebraMap Rloc Cbar)
      (S : CurveModel (ResidueField A) Fs)
      (e₀ : S.C ⟶ pullback mcurve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ)))) (_ : IsIso e₀)
      (_ : e₀ ≫ pullback.snd _ _ = S.toBase),
      ∀ (xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) mcurve)
        (x : {q : Spec (CommRingCat.of Cbar) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
        (y : {q : Spec (CommRingCat.of (ResidueField A)) ⟶ S.C // q ≫ S.toBase = 𝟙 _}),
        x.1 ≫ e ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom A.subtype) ≫ xA.1 →
        y.1 ≫ e₀ ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (residue A)) ≫ xA.1 →
        S.pointEquivPlace y = placeReductionQExpModL (D1_gamma1 N A good lies).2 (M.pointEquivPlace x) := by
  obtain ⟨ρ,hρ,S,e₀,iS,bS,red,valid,agree⟩ := @compatible_special_fibre N _ (Gamma1 N) le_rfl
    (Gamma1_in_Gamma0 N) r _ good jone ⟨rational_coordinate_ne_zero N⟩ rfl A lies inferInstance M e hcFin hcInf
  obtain rfl := place_specialization_eq good A lies (D1_gamma1 N A good lies).2 red valid
  exact ⟨ρ,hρ,S,e₀,iS,bS,agree⟩

end OggCES.J1.GoodReduction

