module

public import OggCES.AffineNormDegrees

/-! Residue-field degrees of closed points in affine charts. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CompactWeil
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts GlobalTate
open scoped Polynomial RatFunc
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable {X : Scheme.{0}} (k : Type) [Field k] (f : X ⟶ Spec (.of k))

set_option backward.isDefEq.respectTransparency false in
theorem residueDegree_on_chart (R : Type) [CommRing R] [Algebra k R]
    (i : Spec (.of R) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (p : PrimeSpectrum R) [p.asIdeal.IsMaximal] :
    residueDegree f (i p) = Module.finrank k (R ⧸ p.asIdeal) := by
  let a := Spec.preimage (X.fromSpecResidueField (i p) ≫ f)
  let e := asIso (i.residueFieldMap p) ≪≫ Scheme.Spec.residueFieldIso (.of R) p
  let := residueAlgebra f (i p)
  have h : a ≫ e.hom = CommRingCat.ofHom (algebraMap k p.asIdeal.ResidueField) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    change Spec.map (i.residueFieldMap p ≫ _) ≫ _ = _
    rw [Spec.map_comp,Category.assoc,← Category.assoc _ (X.fromSpecResidueField _),
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,Category.assoc,hi]
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,← Category.assoc,
      ← Spec.map_comp]
    simp only [← Spec.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k R p.asIdeal.ResidueField).symm
  let e₁ : X.residueField (i p) ≃ₐ[k] p.asIdeal.ResidueField :=
    { e.commRingCatIsoToRingEquiv with
      map_smul' c t := by
        have hc := congrArg (fun g : CommRingCat.of k ⟶ _ ↦ g.hom c) h
        change e.hom.hom (c • t) = c • e.hom.hom t
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        exact congrArg (· * _) hc }
  let e₂ := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k (R ⧸ p.asIdeal) p.asIdeal.ResidueField)
    p.asIdeal.bijective_algebraMap_quotient_residueField
  exact (e₁.trans e₂.symm).toLinearEquiv.finrank_eq

theorem residueDegree_positive [LocallyOfFiniteType f] (x : closedPoints X) :
    0 < residueDegree f x.val := by
  let := residueAlgebra f x.val
  let a := Spec.preimage (X.fromSpecResidueField x.val ≫ f)
  have h : IsFinite (X.fromSpecResidueField x.val ≫ f) := by
    have := isClosed_singleton_iff_isClosedImmersion.mp x.property
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  have ha : a.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact h
  let : Module.Finite k (X.residueField x.val) := ha
  exact Module.finrank_pos

attribute [local instance] constantsOnAffine
variable [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "R₀" => affineRing k N hn
local notation "X₀" => model k N hn

set_option backward.isDefEq.respectTransparency false in
theorem affineOpen_over :
    affineOpen k N hn ≫ modelToConstants k N hn = Spec.map (CommRingCat.ofHom (algebraMap k R₀)) := by
  change (_ ≫ colimit.ι (chartDiagram k N hn) WalkingSpan.left) ≫
    colimit.desc _ (constantCocone k N hn) = _
  rw [Category.assoc,colimit.ι_desc]
  change Spec.map _ ≫ Spec.map _ = _
  erw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  exact (polynomialBase_C k N hn c).symm

theorem degree_finitePoint (v : IsDedekindDomain.HeightOneSpectrum R₀) :
    residueDegree (modelToConstants k N hn) (finitePoint k N hn v).val =
      Module.finrank k (R₀ ⧸ v.asIdeal) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  exact residueDegree_on_chart k _ R₀ _ (affineOpen_over k N hn)
    (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum R₀)

theorem degree_extend_finite (d : AffinePicard.Div R₀) :
    degree (modelToConstants k N hn) (Finsupp.embDomain (finitePoint k N hn) d) =
      affineDegree k R₀ d := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [hd,he]
  | single w n =>
    rw [Finsupp.embDomain_single,affineDegree_single]
    simp [degree,Finsupp.weight_apply,degree_finitePoint]

theorem compact_finite_part_degree (u : Additive (X₀).functionFieldˣ) :
    degree (modelToConstants k N hn)
      (Finsupp.embDomain (finitePoint k N hn) (restrict k N hn (principal k N hn u))) =
      (Algebra.norm (RatFunc k) (modelFunctionField k N hn u.toMul.val)).intDegree := by
  rw [degree_extend_finite,finiteChart_degree_principal]

end OggCES.J0.CompactWeil
