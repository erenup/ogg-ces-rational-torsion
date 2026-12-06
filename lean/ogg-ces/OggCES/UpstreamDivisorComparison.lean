import OggCES.UpstreamFLT.Def_AlgebraicCurve_PlaceValuation
import OggCES.UpstreamModularDegeneracy
import OggCES.CompactValuationCenter
import OggCES.CompactPointOrders
import OggCES.CompactChartFibers
import OggCES.CompactClassScalarInjection

/-! The normalized discrete places of the Fourier field correspond to the
actual closed points on the two-chart proper normalization. -/

section
noncomputable section

namespace OggCES.J0.UpstreamModular
open AlgebraicGeometry AlgebraicCurve IsDedekindDomain CompactChart NormalizedCharts
  CompactWeil GlobalTate WithZero
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] {N : ℕ} (hn : N ≠ 0)
local notation "L₀" => field k N hn
local notation "C" => model k N hn
local instance : Algebra k L₀ := (field k N hn).toSubalgebra.algebra

private theorem exists_unit_order_one (v : Place k L₀) :
    ∃ u : L₀ˣ, v.ord u.val = 1 := by
  obtain ⟨π,hπ⟩ := v.heightOneSpectrum.valuation_exists_uniformizer L₀
  have h : π ≠ 0 := fun e ↦ exp_ne_zero (hπ.symm.trans (e ▸ map_zero _))
  exact ⟨Units.mk0 π h, by change -log (v.heightOneSpectrum.valuation L₀ π) = 1; simp [hπ]⟩

private theorem multiplier_one (v : Place k L₀) {e : ℤ} (he : 0 < e) {g : L₀ˣ → ℤ}
    (hg : ∀ u : L₀ˣ, v.ord u.val = e * g u) : e = 1 := by
  obtain ⟨u,hu⟩ := exists_unit_order_one hn v
  have h : e ∣ 1 := ⟨g u,hu.symm.trans (hg u)⟩
  exact le_antisymm (Int.le_of_dvd (by decide : (0:ℤ) < 1) h) he

theorem exists_closed_center (v : Place k L₀) :
    ∃ x : closedPoints C, ∀ u : L₀ˣ, v.ord u.val = fourierPrincipal k N hn (.ofMul u) x := by
  obtain ⟨π,hπ⟩ := v.heightOneSpectrum.valuation_exists_uniformizer L₀
  have nz : π ≠ 0 := fun e ↦ exp_ne_zero (hπ.symm.trans (e ▸ map_zero _))
  have small : v.adicValuation π < 1 := by
    change v.heightOneSpectrum.valuation L₀ π < 1
    rw [hπ, ← exp_zero]
    exact exp_lt_exp.mpr (by decide)
  obtain ⟨x,e,he,h⟩ := CompactPlaces.exists_center_over hn v.adicValuation
    (fun a ↦ v.mem_iff_adicValuation_le_one.mp (v.algebraMap_mem' a)) nz small
  have heq := multiplier_one hn v he h
  exact ⟨x,fun u ↦ by simpa only [Place.ord,heq,one_mul] using h u⟩

def center (v : Place k L₀) : closedPoints C := (exists_closed_center hn v).choose

theorem center_order (v : Place k L₀) (u : L₀ˣ) :
    v.ord u.val = fourierPrincipal k N hn (.ofMul u) (center hn v) :=
  (exists_closed_center hn v).choose_spec u

theorem chart_center (s : Bool) (p : HeightOneSpectrum (ring s k N hn)) :
    center hn (Place.ofHeightOneSpectrum (K := k) (F := L₀) p) = point s k N hn p := by
  let v := Place.ofHeightOneSpectrum (K := k) (F := L₀) p
  obtain ⟨e,he,h⟩ := OpenPlaceSeparation.order_multiplier p
    (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := k) (F := L₀) p).symm
  have heq : e = 1 := multiplier_one hn v he (fun u ↦ h u.val)
  apply point_ext_orders
  intro u
  rw [← center_order, principal_order]
  exact (h u.val).trans (by rw [heq,one_mul])

theorem center_injective : Function.Injective (center (k := k) hn) := by
  intro v w eqn
  apply Place.ext
  rw [← v.adicValuation_valuationSubring, ← w.adicValuation_valuationSubring]
  apply congrArg Valuation.valuationSubring
  ext x
  by_cases h : x = 0
  · simp [h]
  let u := Units.mk0 x h
  have ords := (center_order hn v u).trans ((eqn ▸ center_order hn w u).symm)
  change -log (v.adicValuation x) = -log (w.adicValuation x) at ords
  simpa only [exp_log (v.adicValuation_ne_zero h),exp_log (w.adicValuation_ne_zero h)] using
    congrArg exp (neg_inj.mp ords)

theorem center_surjective : Function.Surjective (center (k := k) hn) := by
  intro x
  obtain ⟨s,p,rfl⟩ := cover k N hn x
  exact ⟨_,chart_center hn s p⟩

def placeEquiv : Place k L₀ ≃ closedPoints C :=
  Equiv.ofBijective (center hn) ⟨center_injective hn,center_surjective hn⟩

def divisorEquiv : Divisor k L₀ ≃+ Weil C :=
  Finsupp.domCongr (placeEquiv hn)


theorem divisorEquiv_apply_center (d : Divisor k L₀) (v : Place k L₀) :
    divisorEquiv hn d (center hn v) = d v := by
  change (Finsupp.equivMapDomain (placeEquiv hn) d) ((placeEquiv hn) v) = _
  simp

theorem principal_iff (d : Divisor k L₀) :
    d ∈ Divisor.principal ↔ divisorEquiv hn d ∈ (principal k N hn).range := by
  rw [← CompactChart.fourierRange N hn k]
  constructor
  · rintro ⟨f,hf,orders⟩
    let u := Units.mk0 f hf
    refine ⟨Additive.ofMul u,?_⟩
    ext x
    obtain ⟨v,rfl⟩ := center_surjective hn x
    rw [divisorEquiv_apply_center, ← center_order]
    exact (orders v).symm
  · rintro ⟨u,h⟩
    refine ⟨u.toMul.val,u.toMul.ne_zero,fun v ↦ ?_⟩
    rw [center_order,← divisorEquiv_apply_center hn d v,← h]
    rfl

def classEquiv : AlgebraicCurve.Pic k L₀ ≃+ classGroup k N hn := by
  apply QuotientAddGroup.congr _ _ (divisorEquiv hn)
  ext d
  obtain ⟨a,rfl⟩ := (divisorEquiv hn).surjective d
  constructor
  · rintro ⟨b,hb,hba⟩
    have eqn : b = a := (divisorEquiv hn).injective hba
    exact (principal_iff hn a).mp (eqn ▸ hb)
  · intro ha
    exact ⟨a,(principal_iff hn a).mpr ha,rfl⟩

open IsDedekindDomain.HeightOneSpectrum IsLocalRing

/-- The residue field of a height-one place agrees with the residue of the chart prime. -/
def primeResidueEquiv {A L : Type*} [CommRing A] [IsDedekindDomain A] [Field L]
    [Algebra k A] [Algebra A L] [IsFractionRing A L] [Algebra k L] [IsScalarTower k A L]
    (p : HeightOneSpectrum A) :
    (A ⧸ p.asIdeal) ≃ₐ[k] (Place.ofHeightOneSpectrum (K := k) (F := L) p).ResidueField := by
  let v := Place.ofHeightOneSpectrum (K := k) (F := L) p
  let B := valuationSubringAtPrime L p
  let := p.isMaximal
  let g := IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) B
  let j : B ≃+* v.toValuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (valuationSubringAtPrime_eq_valuationSubring (K := L) p))
  let e := (RingEquiv.ofBijective _ p.asIdeal.bijective_algebraMap_quotient_residueField).trans
    (ResidueField.mapEquiv (g.toRingEquiv.trans j))
  refine { e with commutes' := ?_ }
  intro c
  change residue v.toValuationSubring
    (j (g (algebraMap A (Localization.AtPrime p.asIdeal) (algebraMap k A c)))) =
    residue v.toValuationSubring (algebraMap k v.toValuationSubring c)
  rw [g.commutes]
  apply congrArg (residue v.toValuationSubring)
  apply Subtype.ext
  exact (IsScalarTower.algebraMap_apply k A L c).symm

theorem place_degree (v : Place k L₀) :
    v.deg = residueDegree (modelToConstants k N hn) (center hn v).val := by
  obtain ⟨s,p,h⟩ := cover k N hn (center hn v)
  have eqn := center_injective hn ((chart_center hn s p).trans h)
  subst v
  rw [chart_center,chart_degree]
  exact (primeResidueEquiv (k := k) (L := L₀) p).toLinearEquiv.finrank_eq.symm

theorem divisor_degree (d : Divisor k L₀) :
    degree (modelToConstants k N hn) (divisorEquiv hn d) = Divisor.degree d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [hd,he]
  | single v n =>
    change degree _ (Finsupp.equivMapDomain (placeEquiv hn) (Finsupp.single v n)) = _
    rw [Finsupp.equivMapDomain_single,Divisor.degree_single]
    simp only [degree,Finsupp.weight_apply,Finsupp.sum_single_index,
      smul_eq_mul,zero_mul]
    change n * _ = n * _
    rw [place_degree hn v]
    rfl

def classOfDegreeZero : Divisor.degZero (K := k) (F := L₀) →+ degreeZeroClasses k N hn :=
  (((QuotientAddGroup.mk' (principal k N hn).range).comp (divisorEquiv hn).toAddMonoidHom).comp
    Divisor.degZero.subtype).codRestrict _ fun d ↦
      ⟨divisorEquiv hn d.val,(divisor_degree hn d.val).trans d.property,rfl⟩

theorem classOfDegreeZero_ker :
    (classOfDegreeZero (k := k) hn).ker =
      (Divisor.principal (K := k) (F := L₀)).addSubgroupOf Divisor.degZero := by
  ext d
  change classOfDegreeZero hn d = 0 ↔ d.val ∈ Divisor.principal
  rw [Subtype.ext_iff]
  change (QuotientAddGroup.mk' (principal k N hn).range (divisorEquiv hn d.val)) = 0 ↔ _
  exact (QuotientAddGroup.eq_zero_iff _).trans (principal_iff hn d.val).symm

theorem classOfDegreeZero_surjective : Function.Surjective (classOfDegreeZero (k := k) hn) := by
  rintro ⟨x,d,hd,rfl⟩
  obtain ⟨w,rfl⟩ := (divisorEquiv hn).surjective d
  exact ⟨⟨w,(divisor_degree hn w).symm.trans hd⟩,rfl⟩

/-- Identification of the upstream Picard group in degree zero with the normalized model's. -/
def pic0Equiv : Pic0 k L₀ ≃+ degreeZeroClasses k N hn :=
  (QuotientAddGroup.quotientAddEquivOfEq (classOfDegreeZero_ker hn).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (classOfDegreeZero_surjective hn))

theorem pic0Equiv_mk (D : Divisor.degZero (K := k) (F := L₀)) :
    pic0Equiv hn (Pic0.mk D) = classOfDegreeZero hn D := rfl

/-- Transport of degree-zero divisor classes across an equality of function fields. -/
def pic0FieldTransport {k F : Type*} [Field k] [Field F] [Algebra k F]
    {A B : IntermediateField k F} (h : A = B) : Pic0 k A ≃+ Pic0 k B := by
  subst B
  exact AddEquiv.refl _

/-- The concrete Jacobian used in the upstream Eichler–Shimura theorem. -/
def jacobianEquiv (N : ℕ) [NeZero N] :
    ModularCurve.JZero N ≃+ degreeZeroClasses (AlgebraicClosure ℚ) N (NeZero.ne N) :=
  (pic0FieldTransport (geometric_field (AlgebraicClosure ℚ) N)).trans (pic0Equiv _)

end OggCES.J0.UpstreamModular
