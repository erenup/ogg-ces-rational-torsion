module

public import OggCES.WeilAffineComparison

/-! The divisor-class localization sequence of the compact normalization,
with its actual affine Picard group. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CompactWeil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate
open scoped Polynomial RatFunc
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

local notation "R" => affineRing k N hn
local notation "K" => field k N hn
local notation "C" => model k N hn

private theorem model_jacobson : JacobsonSpace C := by
  let := BinaryProj.model_proper k N hn
  exact LocallyOfFiniteType.jacobsonSpace (modelToConstants k N hn)

private theorem affine_not_field : ¬ IsField R := fun hf ↦
  chart_not_isField _ (parameter_transcendental k N hn) ((finiteChartEquiv k N hn).toMulEquiv.isField_congr.mp hf)

/-- The closed point of the compact curve underlying each height-one
prime of its finite-j chart. -/
def finitePoint : HeightOneSpectrum R ↪ closedPoints C where
  toFun v :=
    let p : Spec (.of R) := ⟨v.asIdeal,v.isPrime⟩
    ⟨affineOpen k N hn p,by
      let := model_jacobson k N hn
      change p ∈ (affineOpen k N hn) ⁻¹' closedPoints C
      rw [(affineOpen k N hn).isOpenEmbedding.preimage_closedPoints]
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr v.isMaximal⟩
  inj' := by
    intro v w h
    have e := (affineOpen k N hn).isOpenEmbedding.injective (congrArg Subtype.val h)
    exact HeightOneSpectrum.ext (congrArg (fun p : PrimeSpectrum R ↦ p.asIdeal) e)

theorem in_finite_chart_iff (x : closedPoints C) :
    x ∈ Set.range (finitePoint k N hn) ↔ x.val ∈ Set.range (affineOpen k N hn) := by
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨⟨v.asIdeal,v.isPrime⟩,rfl⟩
  · rintro ⟨p,hp⟩
    change PrimeSpectrum R at p
    have hcl : p ∈ closedPoints (Spec (.of R)) := preimage_closedPoints_subset
      (affineOpen k N hn).isOpenEmbedding.injective (affineOpen k N hn).continuous (show affineOpen k N hn p ∈ closedPoints C by rw [hp]; exact x.property)
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hcl
    exact ⟨⟨p.asIdeal,p.isPrime,fun h ↦ affine_not_field k N hn (Ring.isField_iff_maximal_bot.mpr (h ▸ hm))⟩,Subtype.ext hp⟩

def restrict : Weil C →+ AffinePicard.Div R :=
  Finsupp.comapDomain.addMonoidHom (finitePoint k N hn).injective

theorem restrict_surjective : Function.Surjective (restrict k N hn) := fun d ↦
  ⟨Finsupp.embDomain (finitePoint k N hn) d,Finsupp.comapDomain_embDomain _ _⟩

/-- Restricting the compact principal divisor gives the existing affine
valuation, with its established normalization. -/
theorem restrict_principal (u : Additive (C).functionFieldˣ) (v : HeightOneSpectrum R) :
    restrict k N hn (principal k N hn u) v =
      -WithZero.log (v.valuation K (modelFunctionField k N hn u.toMul.val)) := by
  let e := order_on_affine (.of R) (affineOpen k N hn) K v u.toMul.val
  let p := (finitePoint k N hn v).val
  let := closed_stalk_dvr k N hn (finitePoint k N hn v)
  change WithZero.log (Ring.ordFrac ((C).presheaf.stalk p) u.toMul.val) = _
  rw [show Ring.ordFrac ((C).presheaf.stalk p) u.toMul.val =
    (v.valuation K (modelFunctionField k N hn u.toMul.val))⁻¹ from e, WithZero.log_inv]

def boundary := (restrict k N hn).ker

theorem mem_boundary_iff (d : Weil C) : d ∈ boundary k N hn ↔
    ∀ x : closedPoints C, x.val ∈ Set.range (affineOpen k N hn) → d x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨v,rfl⟩ := (in_finite_chart_iff k N hn x).mpr hx
    exact DFunLike.congr_fun (AddMonoidHom.mem_ker.mp h) v
  · intro h
    apply AddMonoidHom.mem_ker.mpr
    ext v
    exact h (finitePoint k N hn v) ((in_finite_chart_iff k N hn _).mp ⟨v,rfl⟩)

def openPic : Weil C →+ Additive (CommRing.Pic R) :=
  (AffinePicard.picardClass R K).comp (restrict k N hn)

theorem pic_principal (u : Additive (C).functionFieldˣ) : openPic k N hn (principal k N hn u) = 0 := by
  apply (AffinePicard.class_zero_iff R K _).mpr
  exact ⟨Units.map (modelFunctionField k N hn).toMonoidHom u.toMul,restrict_principal k N hn u⟩

abbrev classGroup := Weil C ⧸ (principal k N hn).range

def classRestriction : classGroup k N hn →+ Additive (CommRing.Pic R) :=
  QuotientAddGroup.lift _ (openPic k N hn) (by
    rintro _ ⟨u,rfl⟩
    exact pic_principal k N hn u)

theorem classRestriction_surjective : Function.Surjective (classRestriction k N hn) := by
  intro y
  obtain ⟨d,hd⟩ := (AffinePicard.picardClass_surjective R K).comp (restrict_surjective k N hn) y
  refine ⟨(d : classGroup k N hn),?_⟩
  rw [classRestriction,QuotientAddGroup.lift_mk]
  exact hd

/-- Exactness of localization: the classes supported outside the affine
chart are exactly the kernel of restriction to its Picard group. -/
theorem localization_exact :
    (classRestriction k N hn).ker = (boundary k N hn).map (QuotientAddGroup.mk' (principal k N hn).range) := by
  ext t
  induction t using QuotientAddGroup.induction_on with
  | _ d =>
    constructor
    · intro hd
      obtain ⟨x,hx⟩ := (AffinePicard.class_zero_iff R K _).mp (show openPic k N hn d = 0 from hd)
      let e := modelFunctionField k N hn
      let u := Additive.ofMul ((Units.mapEquiv e.symm.toMulEquiv) x)
      refine ⟨d - principal k N hn u, ?_, ?_⟩
      · apply AddMonoidHom.mem_ker.mpr
        rw [map_sub,sub_eq_zero]
        ext v
        rw [restrict_principal]
        exact (hx v).trans (by simp [u,e])
      · change (QuotientAddGroup.mk' (principal k N hn).range) (d - principal k N hn u) =
          (QuotientAddGroup.mk' (principal k N hn).range) d
        rw [map_sub,sub_eq_self]
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨u,rfl⟩
    · rintro ⟨b,hb,hb'⟩
      rw [← hb']
      change AffinePicard.picardClass R K (restrict k N hn b) = 0
      rw [AddMonoidHom.mem_ker.mp hb,map_zero]

end OggCES.J0.CompactWeil
