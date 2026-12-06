import OggCES.DyadicJacobianClosure
import Definitions.Def_GaloisRep_RatLocalizedAtResidue
import Theorems.Thm_AlgebraicGeometry_RelPicard_RepresentsRelSubPic_nonempty_poincare_pullbackAlong_mul_iso
import Theorems.Thm_AlgebraicGeometry_RelPicard_RepresentsRelSubPic_nonempty_poincare_pullbackAlong_one_iso

/-! # The integral two-torsion line bundle on the good modular curve -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard
open NeronModelInfra GoodReductionJacobian IsLocalRing OggCES.DyadicClosure
open scoped MonoidalCategory
local prefix:max "↧" => CommRingCat.of

namespace OggCES.DyadicPicard

variable {R : Type} [CommRing R]

/-- A test scheme over R, expressed as a point of Spec R over itself. -/
def toIntegral {T : Scheme.{0}} (t : T ⟶ Spec ↧R) : SchemeHomOver t (affineBase R R) :=
  ⟨t, by rw [show affineBase R R = 𝟙 _ from Spec.map_id _, Category.comp_id]⟩

variable {X : Scheme.{0}} {c : X ⟶ Spec ↧R} {ε : SchemeHomOver (𝟙 _) c}
  {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}

theorem poincare_unit (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Scheme.{0}} (t : T ⟶ Spec ↧R) :
    Nonempty ((h.poincare.pullbackAlong (h.relativeGroupLaw.one t)).L ≅ 𝟙_ _) :=
  h.nonempty_poincare_pullbackAlong_one_iso (P := P) (Over.mk t)

theorem poincare_square (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Scheme.{0}} (t : T ⟶ Spec ↧R) (x : h.relativeGroupLaw.torsionSubset t 2) :
    let E := h.poincare.pullbackAlong x.val
    Nonempty (E.L ⊗ E.L ≅ 𝟙_ _) := by
  let L := h.relativeGroupLaw
  obtain ⟨e⟩ : Nonempty ((h.poincare.pullbackAlong (L.mul t x.val x.val)).L ≅
      (h.poincare.pullbackAlong x.val).L ⊗ (h.poincare.pullbackAlong x.val).L) :=
    h.nonempty_poincare_pullbackAlong_mul_iso (P := P) (T := Over.mk t)
      (schemeHomOverToOverHom x.val) (schemeHomOverToOverHom x.val)
  have sq := x.property
  change L.nsmul t (1+1) x.val = L.one t at sq
  rw [L.nsmul_succ, L.nsmul_one_apply] at sq
  rw [sq] at e
  exact ⟨e.symm ≪≫ (poincare_unit h t).some⟩

/-- Extension of the residue field detects equality of morphisms out of the residue point. -/
theorem spec_epi {k k' : Type} [Field k] [Field k'] (i : k →+* k') :
    Epi (Spec.map (CommRingCat.ofHom i)) := by
  have : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom i)) := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)]
    let := i.toAlgebra
    change Module.Flat k k'
    infer_instance
  have : Surjective (Spec.map (CommRingCat.ofHom i)) := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

end OggCES.DyadicPicard

namespace ModularCurve
open JZeroNeronObjectAtP OggCES.DyadicPicard

/-- Equality of reductions of two integral Jacobian sections already holds
over the prime field. -/
theorem jZero_integral_sections_equal_over_prime_field (N p : ℕ) [NeZero N] [Fact p.Prime]
    [NeZero p] (hN : ¬ p ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (ResidueField A) p] (M : LevelModel N p A) (hJ : M.toLevelData.IsJacobian)
    (x y : SchemeHomOver (affineBase (baseRing p) (baseRing p)) M.D₀.toBase) (z w : JZero N)
    (hx : genPt p ≫ x.1 = (M.pts z).1) (hy : genPt p ≫ y.1 = (M.pts w).1)
    (red : reductionModL A N z = reductionModL A N w) :
    affineBase (baseRing p) (ZMod p) ≫ x.1 = affineBase (baseRing p) (ZMod p) ≫ y.1 := by
  have localize := GaloisRep.isLocalization_ratLocalizedAt (p := p) Fact.out
  let i : ZMod p →+* ResidueField A := ZMod.castHom (dvd_refl p) _
  have factor : i.comp (algebraMap (baseRing p) (ZMod p)) = M.toκ :=
    IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext_int _ _)
  have comp : Spec.map (CommRingCat.ofHom i) ≫ affineBase (baseRing p) (ZMod p) =
      Spec.map (CommRingCat.ofHom M.toκ) := by
    rw [affineBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp, factor]
  have : Epi (Spec.map (CommRingCat.ofHom i)) := OggCES.DyadicPicard.spec_epi i
  apply (cancel_epi (Spec.map (CommRingCat.ofHom i))).mp
  rw [← Category.assoc, ← Category.assoc, comp]
  have base : affineBase (baseRing p) (baseRing p) = 𝟙 _ := Spec.map_id _
  exact (jZero_integral_section_specializes N p hN A hA M hJ x.1 (x.2.trans base) z hx).trans
    ((congrArg (fun u ↦ (M.toLevelData.ptsSp u).1) red).trans
      (jZero_integral_section_specializes N p hN A hA M hJ y.1 (y.2.trans base) w hy).symm)

private theorem jZero_pts_zero {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
    (M : LevelModel N p A) (hJ : M.toLevelData.IsJacobian) : M.pts 0 = M.law.one _ := by
  let := M.law.pointGroup (genPt p)
  let φ : Multiplicative (JZero N) →* SchemeHomOver (genPt p) M.D₀.toBase :=
    MonoidHom.mk' (fun z : Multiplicative (JZero N) ↦ M.pts z.toAdd) (fun u v ↦ hJ.2.2.1 u.toAdd v.toAdd)
  exact φ.map_one

/-- A nonzero rational torsion point in the reduction kernel at two gives
an integral line bundle on the actual good modular curve. Its tensor square
and its restriction to the special fibre over F₂ are trivial, while its
restriction to the geometric generic fibre is nontrivial. -/
theorem jZero_exists_dyadic_line_bundle (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 2)
    [CharP (ResidueField A) 2] (z : JZero N) (nz : z ≠ 0)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧
      ∃ x : M.law.torsionSubset (affineBase (baseRing 2) (baseRing 2)) 2,
        genPt 2 ≫ x.val.1 = (M.pts z).1 ∧
        let E := M.rep.poincare.pullbackAlong x.val
        Nonempty (E.L ⊗ E.L ≅ 𝟙_ _) ∧
        Nonempty ((E.pullbackAlong (toIntegral (affineBase (baseRing 2) (ZMod 2)))).L ≅ 𝟙_ _) ∧
        ¬ Nonempty ((E.pullbackAlong (toIntegral (genPt 2))).L ≅ 𝟙_ _) := by
  obtain ⟨M, hJ, x, gen, _⟩ := jZero_mu_two_closure_of_reduction_eq_zero N hN A hA z nz fixed torsion red
  let L := M.law
  let b := affineBase (baseRing 2) (baseRing 2)
  let k := affineBase (baseRing 2) (ZMod 2)
  have pull_one {T : Scheme.{0}} (t : T ⟶ Spec ↧(baseRing 2)) :
      t ≫ (L.one b).1 = (L.one t).1 :=
    congrArg Subtype.val (L.one_natural b t t (toIntegral t).2)
  have zero := jZero_pts_zero M hJ
  have special := jZero_integral_sections_equal_over_prime_field N 2 hN A hA M hJ x.val (L.one b)
    z 0 gen ((pull_one (genPt 2)).trans (congrArg Subtype.val zero.symm)) (red.trans (map_zero _).symm)
  have hs : postComp x.val (toIntegral k) = L.one k := Subtype.ext (special.trans (pull_one k))
  have hg : postComp x.val (toIntegral (genPt 2)) = M.pts z := Subtype.ext gen
  refine ⟨M, hJ, x, gen, poincare_square (P := algEquivZeroGroupCut _ _) M.rep _ x, ?_, ?_⟩
  · have h := M.rep.poincare.pullbackAlongPullbackAlongIso x.val (toIntegral k)
    rw [hs] at h
    exact ⟨h ≪≫ (poincare_unit (P := algEquivZeroGroupCut _ _) M.rep k).some⟩
  · rintro ⟨e⟩
    have h := M.rep.poincare.pullbackAlongPullbackAlongIso x.val (toIntegral (genPt 2))
    rw [hg] at h
    have h0 := (poincare_unit (P := algEquivZeroGroupCut _ _) M.rep (genPt 2)).some
    have eqn := M.rep.ext_of_iso (genPt 2) (M.pts z) (L.one _) ⟨h.symm ≪≫ e ≪≫ h0.symm⟩
    exact nz (M.pts.injective (eqn.trans zero.symm))

end ModularCurve

