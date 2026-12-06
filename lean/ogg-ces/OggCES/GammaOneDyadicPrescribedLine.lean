import OggCES.GammaOneDyadicMarkedSection
import OggCES.GammaOnePinnedPicardSpecialization
import OggCES.GammaOnePrescribedSquareCharts

/-! # Vertical dyadic congruence for a prescribed rational function on X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction.DyadicModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve IsLocalRing CongruenceSubgroup
open GoodReductionJacobian NeronModelInfra AlgebraicGeometry.RelPicard OggCES.AffineGroupReduction
open OggCES.DyadicPicard OggCES.DyadicClosure OggCES.J1.Cuspidal OggCES.J0
open P2MW.S_ModularCurve_exists_abelianSchemePropertyBundle_model_jH.ModularCurve.JHModelGlue
open scoped MonoidalCategory
local prefix:max "↧" => CommRingCat.of
variable (N : ℕ) [NeZero N]
local notation "Rloc" => GaloisRep.ratLocalizedAt 2
local notation "Fone" => x1FunctionField N
local notation "Cbar" => AlgebraicClosure ℚ
local notation "Fbar" => x1FunctionFieldBar N
local notation "c" => integralCurveMap N 2
local notation "ε" => integralInfinity N 2
local notation "t" => JZeroNeronObjectAtP.genPt 2
local notation "t₀" => affineBase Rloc (ZMod 2)

private theorem prime_equal_of_residue {k : Type} [Field k] [CharP k 2] (i : Rloc →+* k)
    {X : Scheme.{0}} {x y : Spec ↧Rloc ⟶ X}
    (same : Spec.map (CommRingCat.ofHom i) ≫ x = Spec.map (CommRingCat.ofHom i) ≫ y) : t₀ ≫ x = t₀ ≫ y := by
  have := GaloisRep.isLocalization_ratLocalizedAt (p:=2) Nat.prime_two
  let a : ZMod 2 →+* k := ZMod.castHom (dvd_refl 2) _
  have factor : a.comp (algebraMap Rloc (ZMod 2)) = i :=
    IsLocalization.ringHom_ext (Ideal.span {((2:ℕ):ℤ)}).primeCompl (RingHom.ext_int _ _)
  have path : Spec.map (CommRingCat.ofHom a) ≫ t₀ = Spec.map (CommRingCat.ofHom i) := by
    rw [affineBase,← Spec.map_comp,← CommRingCat.ofHom_comp,factor]
  have := spec_epi a
  apply (cancel_epi (Spec.map (CommRingCat.ofHom a))).mp
  rwa [← Category.assoc,← Category.assoc,path]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- On the actual good integral X₁(N), a rational function whose compact divisor
is twice a fixed class reducing to zero has a rational scalar twist and a rational
square correction with Fourier quotient in 1+4 times the vertical valuation ring. -/
theorem vertical_congruence_of_specializing_divisor (good : ¬ 2 ∣ N) (A : ValuationSubring Cbar)
    (lies : A.LiesOverPrime 2) (E : GeometricDegreeZero N)
    (fixed : ∀ σ : GaloisGroup, σ • Pic0.mk E = Pic0.mk E) (nz : Pic0.mk E ≠ 0)
    (kill : (2:ℕ) • Pic0.mk E = 0) (red : reductionQExpModL A (Gamma1 N) (Pic0.mk E) = 0)
    (κ : Foneˣ) (ordκ : ∀ w : GeometricPlace N, w.ord (rationalFunctionHom Fone κ.val) = 2*E.val w) :
    ∃ (a : ℚˣ) (h : Foneˣ) (w : DyadicFourier.localRing), IsUnit (1+4*w) ∧
      (localFourierUnit N 2 (Units.map (algebraMap ℚ Fone).toMonoidHom a * κ/h^2)).val =
        1+4*algebraMap DyadicFourier.localRing (Weierstrass.Frac 2) w := by
  have := GaloisRep.isLocalization_ratLocalizedAt (p:=2) Nat.prime_two
  have := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  have := GaloisRep.isFractionRing_ratLocalizedAt 2
  have := ValuationSubring.charP_residueField_of_liesOverPrime_def Nat.prime_two lies
  have := A.isAlgClosed_residueField_algebraicClosure_rat
  let : IsCurveOver Cbar ↥Fbar := isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 Cbar N
  let := residue_curve_field (N:=N) A
  obtain ⟨proper,smooth,geom⟩ := integralCurve_good N 2 good
  obtain ⟨M,e,iso,overM,gal,η,φ,base,fin,field⟩ := exists_geometric_integral_fibre N 2
  let m := e ≫ pullback.fst c t
  obtain ⟨finCentre,infCentre⟩ := fourier_chart_centres M m η φ fin field
  obtain ⟨ρ,hρ,S,e₀,iso₀,overS,places⟩ := exists_special_fibre_for_charts good A lies M e finCentre infCentre
  obtain ⟨J,rep,j,abelian,_,lines,points⟩ := exists_normalized_integral_picard N 2 good
  let : IsProper J.toBase := abelian.proper
  let law := rep.relativeGroupLaw (P:=algEquivZeroGroupCut c ε)
  obtain ⟨pm⟩ := points Cbar (algebraMap Rloc Cbar) Fbar M e overM
  let i := (residue A).comp ρ
  obtain ⟨sm⟩ := points (ResidueField A) i (qExpFunctionFieldC (ResidueField A) (Gamma1 N)) S e₀ overS
  have gen : t = geometricGeneric (K:=Cbar) (R:=Rloc) := by rw [geometricGeneric,← Spec.map_comp]; rfl
  obtain ⟨x,xg,_⟩ := rational_integral_two_section law t gen pm.equiv pm.add (Pic0.mk E) kill nz
    (fun σ ↦ (galois_pts_of_abelJacobi_normalised Fone 2 c ε M e overM gal law j
      pm.equiv pm.add pm.difference σ (Pic0.mk E)).symm.trans (congrArg (fun z ↦ (pm.equiv z).1) (fixed σ)))
  have compare := specialize_normalized_section good A lies c ε M e overM ρ hρ S e₀ overS places pm sm
  have redPt (v : SchemeHomOver (affineBase Rloc Rloc) J.toBase) (z : JOne N) (hz : t ≫ v.1 = (pm.equiv z).1) :=
    compare z v.1 (v.2.trans affineBase_self) hz
  have g0 := (identity_pullback law t).trans (congrArg Subtype.val (identity_point law t pm.equiv pm.add).symm)
  have equal := (redPt x.val (Pic0.mk E) xg).trans ((congrArg (fun z ↦ (sm.equiv z).1)
    (red.trans (map_zero _).symm)).trans (redPt (law.one _) 0 g0).symm)
  have special := (prime_equal_of_residue i equal).trans (identity_pullback law t₀)
  obtain ⟨L,invert,square,sp,C,cls⟩ := line_of_marked_two_section N good E J rep j lines M e overM pm x xg special
  obtain ⟨a,charts⟩ := square_charts_of_frame_class N good M m η φ base field L invert square sp E C cls κ ordκ
  let y := Units.map (algebraMap ℚ Fone).toMonoidHom a * κ
  obtain ⟨h,w,unit,eqn⟩ := fourier_vertical_from_square_charts N good φ y charts
  exact ⟨a,h,w,unit,eqn⟩

end OggCES.J1.GoodReduction.DyadicModel

