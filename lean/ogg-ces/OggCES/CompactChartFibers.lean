import OggCES.ModularCartierField
import OggCES.TensorChartFiberDegree

/-! The closed points in any scalar-extended rational fiber are exactly
the height-one primes in either normalized affine chart above that point. -/

section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts GlobalTate
  PlaneNormalization FourierGalois CompactWeil IsDedekindDomain
open scoped Polynomial
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable PlaneNormalization.baseTower
set_option backward.isDefEq.respectTransparency false
variable (s : Bool) (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "A" => ring s k N hn
local notation "R" => ring s ℚ N hn
local notation "π" => modelToRational k N hn
local notation "C" => model k N hn
local notation "Q" => model ℚ N hn

instance chartOpenImmersion : IsOpenImmersion (chart s k N hn) := by
  cases s
  · exact inferInstanceAs (IsOpenImmersion (affineOpen k N hn))
  · exact inferInstanceAs (IsOpenImmersion (inverseOpen k N hn))

theorem chart_over : chart s k N hn ≫ modelToConstants k N hn = constantProjection k A := by
  cases s
  · change (_ ≫ colimit.ι (chartDiagram k N hn) WalkingSpan.left) ≫ colimit.desc _ (constantCocone k N hn) = _
    rw [Category.assoc,colimit.ι_desc]
    change Spec.map _ ≫ Spec.map _ = _
    erw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ Subtype.ext rfl)
  · exact colimit.ι_desc (constantCocone k N hn) WalkingSpan.right

theorem chartScalarSquare : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) (chart s k N hn)
    (chart s ℚ N hn) π := by
  apply IsPullback.of_bot _ (natural_chart s k N hn).symm (model_scalar_square k N hn)
  rw [chart_over,chart_over]
  exact affine_scalar_square (scalar s k N hn)

theorem chart_range_preimage : Set.range (chart s k N hn) = π ⁻¹' Set.range (chart s ℚ N hn) := by
  let e := (chartScalarSquare s k N hn).isoPullback
  let f := chart s ℚ N hn
  have eq : e.hom ≫ pullback.snd f π = chart s k N hn := (chartScalarSquare s k N hn).isoPullback_hom_snd
  rw [← eq]
  change Set.range (pullback.snd f π ∘ e.hom) = _
  rw [Set.range_comp,e.hom.surjective.range_eq,Set.image_univ,Scheme.Pullback.range_snd]

def chartFiberEquiv (v : HeightOneSpectrum R) : TensorChartPlaces.Above R A v ≃
    {x : closedPoints C // π x.val = (point s ℚ N hn v).val} := by
  let m (w : TensorChartPlaces.Above R A v) : {x : closedPoints C // π x.val = (point s ℚ N hn v).val} :=
    ⟨point s k N hn w.val,point_above s k N hn v w.val w.property⟩
  apply Equiv.ofBijective m
  constructor
  · intro a b hab
    exact Subtype.ext (point_injective s k N hn (congrArg Subtype.val hab))
  · intro x
    let j := chart s ℚ N hn
    let i := chart s k N hn
    let a : PrimeSpectrum R := ⟨v.asIdeal,v.isPrime⟩
    have hx : π x.val.val = j a := x.property.trans (point_chart s ℚ N hn v)
    have mem : x.val.val ∈ Set.range i := by
      rw [show i = chart s k N hn from rfl,chart_range_preimage]
      exact ⟨a,hx.symm⟩
    obtain ⟨b,hb⟩ := mem
    let g := Spec.map (CommRingCat.ofHom (algebraMap R A))
    have comm : j (g b) = π (i b) :=
      congrArg (fun t : Spec (.of A) ⟶ Q ↦ t b) (natural_chart s k N hn).symm
    have ha := j.isOpenEmbedding.injective (comm.trans ((congrArg π hb).trans hx))
    have under : b.asIdeal.LiesOver v.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal ha).symm⟩
    have nz := TensorChartPlaces.mapped_ne_bot k R A (scalar s k N hn) rfl v
    let w : HeightOneSpectrum A := ⟨b.asIdeal,b.isPrime,fun zero ↦
      nz (le_bot_iff.mp (zero ▸ Ideal.map_le_iff_le_comap.mpr under.over.le))⟩
    exact ⟨⟨w,under⟩,Subtype.ext (Subtype.ext ((point_chart s k N hn w).trans hb))⟩

theorem chart_degree (v : HeightOneSpectrum A) : residueDegree (modelToConstants k N hn) (point s k N hn v).val =
    Module.finrank k (A ⧸ v.asIdeal) := by
  rw [point_chart]
  let : v.asIdeal.IsMaximal := v.isMaximal
  exact residueDegree_on_chart k _ A (chart s k N hn) (chart_over s k N hn) (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum A)

end OggCES.J0.CompactChart
