import OggCES.NormalizedInfinityChart

/-! Tate-disc centers as valued points of the glued normalization. The
residue map is the limit of the actual regular meromorphic germ. -/

section
noncomputable section
namespace OggCES.J0.TatePoint

open Filter WithZero IsDedekindDomain DiscCenter GlobalTate PlaneNormalization
open scoped Topology Polynomial TensorProduct
attribute [local instance] FourierBaseChange.planeAlgebra

variable {L : Type*} [NontriviallyNormedField L]

private theorem val_nonneg {o : WithTop ℤ} (h : expNegOrder o ≤ 1) : 0 ≤ o := by
  cases o with
  | top => simp
  | coe a =>
    rw [expNegOrder_coe,← exp_zero,exp_le_exp] at h
    exact_mod_cast (show 0 ≤ a by omega)

theorem val_pos {o : WithTop ℤ} : expNegOrder o < 1 ↔ 0 < o := by
  cases o with
  | top => simp
  | coe a => rw [expNegOrder_coe,← exp_zero,exp_lt_exp]; norm_cast; omega

theorem exists_limit {β : L} (g : germs β) (h : germValuation β g ≤ 1) :
    ∃ a : L, g.val.Tendsto (𝓝 a) := by
  obtain ⟨_,F,hF,rfl⟩ := g
  exact tendsto_nhds_of_meromorphicOrderAt_nonneg hF (val_nonneg h)

theorem unique_limit {β : L} (g : Germ (𝓝[≠] β) L) {a b : L}
    (ha : g.Tendsto (𝓝 a)) (hb : g.Tendsto (𝓝 b)) : a = b := by
  induction g using Germ.inductionOn with
  | _ F => exact tendsto_nhds_unique (Germ.coe_tendsto.mp ha) (Germ.coe_tendsto.mp hb)

variable (p : ℕ) [Fact p.Prime] (W : Type*) [NontriviallyNormedField W]
  [CompleteSpace W] [NormedAlgebra ℚ_[p] W] [CharZero W] (N : ℕ) (hN : N ≠ 0)
  (β : W) (nb : β ≠ 0) (hb : ‖β‖ < 1)

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.finiteField
  GlobalTate.scalarTower GlobalTate.separable
local notation "A" => regular W N hN
local notation "ρ" => LevelBaseChange.realization p W N hN β hb

include nb in
theorem integral_tendsto (a : A) : ∃ c : W, (ρ a.val).val.Tendsto (𝓝 c) := by
  obtain ⟨v,hv,_⟩ := unique_center p W N hN β nb hb
  apply exists_limit
  exact (DFunLike.congr_fun hv a.val).le.trans (v.valuation_le_one (K := field W N hN) a)

def value (a : A) : W := (integral_tendsto p W N hN β nb hb a).choose

theorem value_spec (a : A) : (ρ a.val).val.Tendsto (𝓝 (value p W N hN β nb hb a)) :=
  (integral_tendsto p W N hN β nb hb a).choose_spec

omit [CompleteSpace W] [CharZero W] in
theorem sum_limit {β : W} (g h : Germ (𝓝[≠] β) W) {a b : W}
    (hg : g.Tendsto (𝓝 a)) (hh : h.Tendsto (𝓝 b)) : (g+h).Tendsto (𝓝 (a+b)) := by
  induction g using Germ.inductionOn with | _ F =>
    induction h using Germ.inductionOn with | _ G => exact (Germ.coe_tendsto.mp hg).add (Germ.coe_tendsto.mp hh)

omit [CompleteSpace W] [CharZero W] in
theorem prod_limit {β : W} (g h : Germ (𝓝[≠] β) W) {a b : W}
    (hg : g.Tendsto (𝓝 a)) (hh : h.Tendsto (𝓝 b)) : (g*h).Tendsto (𝓝 (a*b)) := by
  induction g using Germ.inductionOn with | _ F =>
    induction h using Germ.inductionOn with | _ G => exact (Germ.coe_tendsto.mp hg).mul (Germ.coe_tendsto.mp hh)

/-- Specialization of global regular functions at β is an actual W-valued point. -/
def evaluation (p : ℕ) [Fact p.Prime] (W : Type*) [NontriviallyNormedField W]
    [CompleteSpace W] [NormedAlgebra ℚ_[p] W] [CharZero W] (N : ℕ) (hN : N ≠ 0)
    (β : W) (nb : β ≠ 0) (hb : ‖β‖ < 1) : regular W N hN →ₐ[W] W where
  toFun := value p W N hN β nb hb
  map_one' := unique_limit _ (value_spec p W N hN β nb hb 1) (by simp only [OneMemClass.coe_one,map_one]; exact tendsto_const_nhds)
  map_zero' := unique_limit _ (value_spec p W N hN β nb hb 0) (by simp only [ZeroMemClass.coe_zero,map_zero]; exact tendsto_const_nhds)
  map_add' a b := unique_limit _ (value_spec p W N hN β nb hb (a+b)) (by
    change (LevelBaseChange.realization p W N hN β hb (a.val+b.val)).val.Tendsto _
    rw [map_add]
    exact sum_limit _ _ _ (value_spec p W N hN β nb hb a) (value_spec p W N hN β nb hb b))
  map_mul' a b := unique_limit _ (value_spec p W N hN β nb hb (a*b)) (by
    change (LevelBaseChange.realization p W N hN β hb (a.val*b.val)).val.Tendsto _
    rw [map_mul]
    exact prod_limit _ _ _ (value_spec p W N hN β nb hb a) (value_spec p W N hN β nb hb b))
  commutes' c := unique_limit _ (value_spec p W N hN β nb hb (algebraMap W (regular W N hN) c)) (by
    change (LevelBaseChange.realization p W N hN β hb (algebraMap W (field W N hN) c)).val.Tendsto (𝓝 c)
    rw [AlgHom.commutes]
    exact tendsto_const_nhds)

theorem evaluation_zero_iff (a : A) :
    evaluation p W N hN β nb hb a = 0 ↔ germValuation β (ρ a.val) < 1 := by
  have lim := value_spec p W N hN β nb hb a
  obtain ⟨F,hF,eqn⟩ := (ρ a.val).property
  change evaluation p W N hN β nb hb a = 0 ↔ expNegOrder (germOrder β (ρ a.val).val) < 1
  rw [← eqn,val_pos]
  change _ ↔ 0 < meromorphicOrderAt F β
  rw [← tendsto_zero_iff_meromorphicOrderAt_pos hF]
  rw [← eqn] at lim
  change Tendsto F (𝓝[≠] β) (𝓝 (evaluation p W N hN β nb hb a)) at lim
  exact ⟨fun h ↦ h ▸ lim,fun h ↦ tendsto_nhds_unique lim h⟩

theorem kernel_is_center :
    ∃! v : HeightOneSpectrum A, RingHom.ker (evaluation p W N hN β nb hb).toRingHom = v.asIdeal := by
  obtain ⟨v,hv,_⟩ := unique_center p W N hN β nb hb
  have ker : RingHom.ker (evaluation p W N hN β nb hb).toRingHom = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker]
    exact (evaluation_zero_iff p W N hN β nb hb a).trans
      ((DFunLike.congr_fun hv a.val) ▸ v.valuation_lt_one_iff_mem (K := field W N hN) a)
  exact ⟨v,ker,fun x hx ↦ HeightOneSpectrum.ext (hx.symm.trans ker)⟩

/-- The closed point is rational over W, even when W is not algebraically closed. -/
def residueEquiv : (A ⧸ RingHom.ker (evaluation p W N hN β nb hb).toRingHom) ≃ₐ[W] W :=
  Ideal.quotientKerAlgEquivOfSurjective (f := evaluation p W N hN β nb hb)
    (fun c ↦ ⟨algebraMap W A c,(evaluation p W N hN β nb hb).commutes c⟩)

theorem evaluation_of_representative (a : A) (F : W → W) (cont : ContinuousAt F β)
    (repr : (ρ a.val).val = (F : Germ (𝓝[≠] β) W)) : evaluation p W N hN β nb hb a = F β := by
  have lim := value_spec p W N hN β nb hb a
  rw [repr] at lim
  exact tendsto_nhds_unique (Germ.coe_tendsto.mp lim) cont.continuousWithinAt

/-- Both coordinates of the W-valued point are the values of the actual
Tate functions, with no residue extension. -/
theorem plane_coordinates :
    ∃ a b : A, a.val.val = j W ∧ b.val.val = jN W N hN ∧
      evaluation p W N hN β nb hb a = TateJ.j β ∧ evaluation p W N hN β nb hb b = TateJ.j (β^N) := by
  let _ : IsUltrametricDist W := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let a : A := ⟨polynomialBase W N hN Polynomial.X,(show IsIntegral W[X] (algebraMap W[X] (field W N hN) Polynomial.X) from isIntegral_algebraMap)⟩
  let b' : field W N hN := algebraMap (FourierBaseChange.plane W N hN) (field W N hN) (second W N hN)
  have ib : IsIntegral (FourierBaseChange.plane W N hN) b' := isIntegral_algebraMap
  have ib' : IsIntegral W[X] b' := by
    have h := SetLike.ext_iff.mp (normalization_eq W N hN) b'
    exact h.mpr ib
  let b : A := ⟨b',ib'⟩
  have hβ : ‖β^N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb hN
  have ha {v : W} (nv : v ≠ 0) (hv : ‖v‖ < 1) : AnalyticAt W TateJ.j v :=
    (TateJ.analyticAt_value JFourier.unitSeries hv).div analyticAt_id nv
  refine ⟨a,b,polynomialBase_X W N hN,rfl,evaluation_of_representative p W N hN β nb hb a TateJ.j
    (ha nb hb).continuousAt ?_,evaluation_of_representative p W N hN β nb hb b (fun v : W ↦ TateJ.j (v^N))
    ((ha (pow_ne_zero _ nb) hβ).comp (f := fun v : W ↦ v^N) (analyticAt_id.pow N)).continuousAt ?_⟩
  · have eqn : a.val = ⟨JFourier.asLaurent W IntegralFourier.j,IntermediateField.subset_adjoin _ _ (by simp)⟩ :=
      Subtype.ext (polynomialBase_X W N hN)
    rw [eqn,LevelBaseChange.realization_j,PadicDisc.integralGerm_j]
  · change (ρ ⟨JFourier.asLaurent W (IntegralFourier.substitute N hN IntegralFourier.j),_⟩).val = _
    rw [LevelBaseChange.realization_jN,TateLevel.integralGerm_dilated_j]

open AlgebraicGeometry CategoryTheory

/-- A geometric point in the finite-j chart of the two-chart model. -/
def onCurve (W : Type) [NontriviallyNormedField W] [CompleteSpace W] [NormedAlgebra ℚ_[p] W] [CharZero W]
    (β : W) (nb : β ≠ 0) (hb : ‖β‖ < 1) :
    Spec (.of W) ⟶ NormalizedCharts.model W N hN :=
  Spec.map (CommRingCat.ofHom (evaluation p W N hN β nb hb).toRingHom) ≫ NormalizedCharts.affineOpen W N hN


/-- Distinct Tate parameters give distinct W-valued morphisms, including
after the open immersion into the glued curve. -/
theorem onCurve_injective (W : Type) [NontriviallyNormedField W] [CompleteSpace W]
    [NormedAlgebra ℚ_[p] W] [CharZero W] :
    Function.Injective (fun t : {β : W // β ≠ 0 ∧ ‖β‖ < 1} ↦ onCurve p N hN W t.val t.property.1 t.property.2) := by
  let _ : IsUltrametricDist W := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  intro t u eqn
  have maps := Spec.map_injective ((cancel_mono (NormalizedCharts.affineOpen W N hN)).mp eqn)
  obtain ⟨a,_,a1,_,v1,_⟩ := plane_coordinates p W N hN t.val t.property.1 t.property.2
  obtain ⟨b,_,b1,_,v2,_⟩ := plane_coordinates p W N hN u.val u.property.1 u.property.2
  have ab : a = b := Subtype.ext (Subtype.ext (a1.trans b1.symm))
  apply Subtype.ext
  apply TateJ.injOn_j t.property u.property
  exact v1.symm.trans ((congrArg (fun f : CommRingCat.of (regular W N hN) ⟶ CommRingCat.of W ↦ f a) maps).trans (ab ▸ v2))

end OggCES.J0.TatePoint
