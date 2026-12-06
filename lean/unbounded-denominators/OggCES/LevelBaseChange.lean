module

public import OggCES.TateJLevelGerms
public import OggCES.BoundedDiscIdentity
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Comparison of the global Laurent-series field and the germs of the two level coordinates. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.LevelBaseChange

open Filter Function
open scoped Topology Polynomial IntermediateField

section Graph

variable {k E F K : Type*} [Field k] [Field E] [Algebra k E] [Field F] [Algebra k F] [Field K]
variable (e : K →+* E) (f : K →+* F) (a b : K)

private def graph := Algebra.adjoin k ({(e a,f a),(e b,f b)} : Set (E × F))

private def left : graph (k := k) e f a b →ₐ[k] E :=
  (AlgHom.fst k E F).comp (graph (k := k) e f a b).val

private def right : graph (k := k) e f a b →ₐ[k] F :=
  (AlgHom.snd k E F).comp (graph (k := k) e f a b).val

private theorem left_range : (left (k := k) e f a b).range = Algebra.adjoin k {e a,e b} := by
  rw [left,AlgHom.range_comp,Subalgebra.range_val,graph,AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
  rfl

private theorem right_range : (right (k := k) e f a b).range = Algebra.adjoin k {f a,f b} := by
  rw [right,AlgHom.range_comp,Subalgebra.range_val,graph,AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
  rfl

private theorem pair_zero (h : ∀ (s : Finset K) (c : K → k),
    (∑ i ∈ s, algebraMap k E (c i) * e i) = 0 ↔ (∑ i ∈ s, algebraMap k F (c i) * f i) = 0)
    (z : E × F) (hz : z ∈ Algebra.adjoin k (Set.range (e.prod f))) : z.1 = 0 ↔ z.2 = 0 := by
  classical
  let pair := e.prod f
  have mem : z ∈ (Algebra.adjoin k (Set.range pair)).toSubmodule := hz
  rw [Algebra.adjoin_eq_span,show Submonoid.closure (Set.range pair) = pair.range.toSubmonoid from
    Submonoid.closure_eq pair.range.toSubmonoid] at mem
  obtain ⟨d, eqn⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := (pair : K → E × F))).mp mem
  have el := congrArg Prod.fst eqn
  have er := congrArg Prod.snd eqn
  simp only [Finsupp.sum,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd] at el er
  rw [← el,← er]
  change (∑ i ∈ d.support, d i • e i) = 0 ↔ (∑ i ∈ d.support, d i • f i) = 0
  simpa only [Algebra.smul_def] using h d.support d

/-- If scalar-linear relations amongst the arithmetic elements agree in two
fields, their two-generator function fields are canonically identified. -/
private theorem exists_realization (h : ∀ (s : Finset K) (c : K → k),
    (∑ i ∈ s, algebraMap k E (c i) * e i) = 0 ↔ (∑ i ∈ s, algebraMap k F (c i) * f i) = 0) :
    ∃ g : IntermediateField.adjoin k ({e a,e b} : Set E) →ₐ[k] F,
      (∀ x : K, ∀ hx : e x ∈ IntermediateField.adjoin k {e a,e b}, g ⟨e x,hx⟩ = f x) ∧
      g.fieldRange = IntermediateField.adjoin k {f a,f b} := by
  classical
  let D := graph (k := k) e f a b
  let l := left (k := k) e f a b
  let r := right (k := k) e f a b
  let pair := e.prod f
  have hsub : graph (k := k) e f a b ≤ Algebra.adjoin k (Set.range pair) := by
    apply Algebra.adjoin_mono
    rintro _ (rfl | h')
    · exact ⟨a,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp h'
    exact ⟨b,rfl⟩
  have il : Injective l := (injective_iff_map_eq_zero _).mpr fun z hz ↦
    Subtype.ext (Prod.ext hz ((pair_zero e f h z.val (hsub z.property)).mp hz))
  have ir : Injective r := (injective_iff_map_eq_zero _).mpr fun z hz ↦
    Subtype.ext (Prod.ext ((pair_zero e f h z.val (hsub z.property)).mpr hz) hz)
  let : IsDomain D := il.isDomain l
  let M := FractionRing D
  let l' : M →ₐ[k] E := IsFractionRing.liftAlgHom il
  let r' : M →ₐ[k] F := IsFractionRing.liftAlgHom ir
  have EL : l'.fieldRange = IntermediateField.adjoin k {e a,e b} :=
    IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq il (left_range e f a b)
  let equiv := l'.equivFieldRange.trans (IntermediateField.equivOfEq EL)
  let g := r'.comp equiv.symm.toAlgHom
  have first (u : M) : ((equiv u : IntermediateField.adjoin k {e a,e b}) : E) = l' u := rfl
  have compat (x : K) (hx : e x ∈ IntermediateField.adjoin k {e a,e b}) : g ⟨e x,hx⟩ = f x := by
    let u : M := equiv.symm ⟨e x,hx⟩
    have hu : l' u = e x := by rw [← first]; simp [u]
    obtain ⟨v,w,hw,fr⟩ := IsFractionRing.div_surjective D u
    have wn : w ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hw
    have ln : l w ≠ 0 := (map_ne_zero_iff _ il).mpr wn
    have rn : r w ≠ 0 := (map_ne_zero_iff _ ir).mpr wn
    have va (v : D) : l' (algebraMap D M v) = l v := IsFractionRing.lift_algebraMap (g := l.toRingHom) il v
    have vb (v : D) : r' (algebraMap D M v) = r v := IsFractionRing.lift_algebraMap (g := r.toRingHom) ir v
    rw [← fr,map_div₀,va,va,div_eq_iff ln] at hu
    let S := Algebra.adjoin k (Set.range pair)
    have mem : pair x * w.val - v.val ∈ S := S.sub_mem
      (S.mul_mem (Algebra.subset_adjoin ⟨x,rfl⟩) (hsub w.property)) (hsub v.property)
    have eqn := (pair_zero e f h _ mem).mp (sub_eq_zero.mpr hu.symm)
    change f x * r w - r v = 0 at eqn
    change r' u = _
    rw [← fr,map_div₀,vb,vb,div_eq_iff rn]
    exact (sub_eq_zero.mp eqn).symm
  refine ⟨g,compat,?_⟩
  have eqn : g.fieldRange = r'.fieldRange := by
    ext x
    exact ⟨fun ⟨u,hu⟩ ↦ ⟨equiv.symm u,hu⟩, fun ⟨u,hu⟩ ↦ ⟨equiv u,by simpa [g] using hu⟩⟩
  rw [eqn]
  exact IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq ir (right_range e f a b)

end Graph


section Series

variable (p : ℕ) [Fact p.Prime]
variable (L : Type*) [NontriviallyNormedField L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]
variable [CharZero L]

private abbrev intSeriesFraction := algebraMap (PowerSeries ℤ) IntegralFourier.K

omit [CompleteSpace L] in
private theorem laurent_integral_series (A : PowerSeries ℤ) :
    JFourier.asLaurent L (intSeriesFraction A) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (Int.castRingHom L) A) := by
  rw [JFourier.asLaurent, RingHom.comp_apply, IntegralFourier.specialize_series, IsFractionRing.lift_algebraMap]

omit [CompleteSpace L] in
private theorem laurent_sum_zero {ι : Type*} [Fintype ι] (c : ι → L) (A : ι → PowerSeries ℤ) :
    (∑ i, algebraMap L (LaurentSeries L) (c i) * JFourier.asLaurent L (intSeriesFraction (A i))) = 0 ↔
      ∀ n : ℕ, ∑ i, c i * ((A i).coeff n : L) = 0 := by
  let C := PowerSeries.C (R := L)
  let t := ∑ i, C (c i) * PowerSeries.map (Int.castRingHom L) (A i)
  have eqn : HahnSeries.ofPowerSeries ℤ L t = ∑ i, algebraMap L (LaurentSeries L) (c i) * JFourier.asLaurent L (intSeriesFraction (A i)) := by
    simp only [t,C,map_sum,map_mul,HahnSeries.ofPowerSeries_C,laurent_integral_series,
      LaurentSeries.algebraMap_apply]
  rw [← eqn, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  constructor
  · intro h n
    simpa [t,C] using congrArg (PowerSeries.coeff n) h
  · intro h
    exact PowerSeries.ext fun n ↦ by simpa [t,C] using h n

omit [CharZero L] in
private theorem germ_sum_zero {ι : Type*} [Fintype ι] (c : ι → L) (A : ι → PowerSeries ℤ)
    (β : L) (hb : ‖β‖ < 1) :
    (∑ i, algebraMap L (DiscCenter.germs β) (c i) * PadicDisc.integralGerm p L β hb (intSeriesFraction (A i))) = 0 ↔
      (fun q ↦ ∑ i, c i * TateJ.value (A i) q) =ᶠ[𝓝[≠] β] 0 := by
  let v (i : ι) := fun q : L ↦ c i * TateJ.value (A i) q
  let G := Germ.coeRingHom (R := L) (𝓝[≠] β)
  let ρ := PadicDisc.integralGerm p L β hb
  have eqn : (DiscCenter.germs β).subtype (∑ i, algebraMap L (DiscCenter.germs β) (c i) * ρ (intSeriesFraction (A i))) = G (∑ i, v i) := by
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((TateLevel.constants L β (c i)).val * (ρ (intSeriesFraction (A i))).val) = _
    rw [PadicDisc.integralGerm_series]
    rfl
  rw [← (map_eq_zero_iff (DiscCenter.germs β).subtype Subtype.val_injective),eqn]
  change ((∑ i, v i : L → L) : Germ (𝓝[≠] β) L) = ((0 : L → L) : Germ (𝓝[≠] β) L) ↔ _
  rw [Germ.coe_eq]
  have hsum : (∑ i, v i) = (fun q ↦ ∑ i, c i * TateJ.value (A i) q) := by
    funext q
    simp [v,Finset.sum_apply]
  rw [hsum]

omit [CompleteSpace L] [CharZero L] in
private theorem clear_sum {E : Type*} [Field E] [Algebra L E] {ι : Type*} [Fintype ι]
    (φ : IntegralFourier.K →+* E) (c : ι → L) (x : ι → IntegralFourier.K)
    (d : PowerSeries ℤ) (nd : d ≠ 0) (A : ι → PowerSeries ℤ)
    (eqn : ∀ i, intSeriesFraction (A i) = intSeriesFraction d * x i) :
    (∑ i, algebraMap L E (c i) * φ (x i)) = 0 ↔ (∑ i, algebraMap L E (c i) * φ (intSeriesFraction (A i))) = 0 := by
  have nd' : φ (intSeriesFraction d) ≠ 0 := (map_ne_zero φ).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℤ) IntegralFourier.K)).mpr nd)
  simp_rw [eqn,map_mul,mul_comm (φ (intSeriesFraction d)),← mul_assoc,← Finset.sum_mul]
  exact (mul_eq_zero_iff_right nd').symm

private theorem linear_relations (β : L) (hb : ‖β‖ < 1)
    (s : Finset IntegralFourier.K) (c : IntegralFourier.K → L) :
    (∑ i ∈ s, algebraMap L (LaurentSeries L) (c i) * JFourier.asLaurent L i) = 0 ↔
      (∑ i ∈ s, algebraMap L (DiscCenter.germs β) (c i) * PadicDisc.integralGerm p L β hb i) = 0 := by
  classical
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let x (i : s) := i.val
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (PowerSeries ℤ)) x
  choose A eqn using hd
  have nd := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have mulEq (i : s) : intSeriesFraction (A i) = intSeriesFraction d.val * x i := by
    simpa only [Algebra.smul_def] using eqn i
  have h := (clear_sum L (JFourier.asLaurent L) (fun i : s ↦ c i.val) x d.val nd A mulEq).trans
    ((laurent_sum_zero L _ A).trans ((BoundedDisc.linear_combination_zero_iff A _ hb).symm.trans ((germ_sum_zero p L _ A β hb).symm.trans
      (clear_sum L (PadicDisc.integralGerm p L β hb) _ x d.val nd A mulEq).symm)))
  rw [← s.sum_attach (fun i ↦ algebraMap L (LaurentSeries L) (c i) * JFourier.asLaurent L i),
    ← s.sum_attach (fun i ↦ algebraMap L (DiscCenter.germs β) (c i) * PadicDisc.integralGerm p L β hb i)]
  exact h

theorem exists_level_realization (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    ∃ g : JFourier.generatedField L N hN →ₐ[L] DiscCenter.germs β,
      (∀ x : IntegralFourier.K, ∀ hx : JFourier.asLaurent L x ∈ JFourier.generatedField L N hN,
        g ⟨JFourier.asLaurent L x,hx⟩ = PadicDisc.integralGerm p L β hb x) ∧
      g.fieldRange = IntermediateField.adjoin L {PadicDisc.integralGerm p L β hb IntegralFourier.j,
        PadicDisc.integralGerm p L β hb (IntegralFourier.substitute N hN IntegralFourier.j)} :=
  exists_realization _ _ _ _ (linear_relations p L β hb)

include p in
/-- Specialize one global level field, with the whole constant field L, into
the actual meromorphic germs at each point of the open disk. -/
def realization (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    JFourier.generatedField L N hN →ₐ[L] DiscCenter.germs β :=
  (exists_level_realization p L N hN β hb).choose

/-- Every integral Fourier fraction belonging to the global level field is
sent to the germ of that very same fraction, including its zeros and poles. -/
theorem realization_fraction (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1)
    (x : IntegralFourier.K) (hx : JFourier.asLaurent L x ∈ JFourier.generatedField L N hN) :
    realization p L N hN β hb ⟨JFourier.asLaurent L x,hx⟩ = PadicDisc.integralGerm p L β hb x :=
  (exists_level_realization p L N hN β hb).choose_spec.1 x hx

theorem realization_j (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    realization p L N hN β hb ⟨JFourier.asLaurent L IntegralFourier.j,
      IntermediateField.subset_adjoin _ _ (by simp)⟩ = PadicDisc.integralGerm p L β hb IntegralFourier.j :=
  realization_fraction p L N hN β hb _ _

theorem realization_jN (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    realization p L N hN β hb ⟨JFourier.asLaurent L (IntegralFourier.substitute N hN IntegralFourier.j),
      IntermediateField.subset_adjoin _ _ (by simp)⟩ =
        PadicDisc.integralGerm p L β hb (IntegralFourier.substitute N hN IntegralFourier.j) :=
  realization_fraction p L N hN β hb _ _

/-- The image consists exactly of rational expressions in the two analytic
Tate germs with constants in L. -/
theorem realization_range (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    (realization p L N hN β hb).fieldRange = IntermediateField.adjoin L
      {PadicDisc.integralGerm p L β hb IntegralFourier.j,
       PadicDisc.integralGerm p L β hb (IntegralFourier.substitute N hN IntegralFourier.j)} :=
  (exists_level_realization p L N hN β hb).choose_spec.2

/-- The single Laurent field is L-isomorphic to the earlier field
constructed separately at each disk point from its two analytic germs. -/
def germEquiv (N : ℕ) (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    JFourier.generatedField L N hN ≃ₐ[L] (TateLevel.levelField p L N hN β hb).restrictScalars L :=
  (realization p L N hN β hb).equivFieldRange.trans (IntermediateField.equivOfEq
    ((realization_range p L N hN β hb).trans (IntermediateField.adjoin_simple_adjoin_simple L _ _).symm))

end Series

end OggCES.J0.LevelBaseChange
