import OggCES.CDTWeakConstantDescent
import OggCES.CDTClearedFourier
import OggCES.MarkedTowerGeneration

/-! Rational principal-level marks belong to the actual bounded-denominator
field. Products of weight-three forms are cleared by the level-two weight
minus twelve unit. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence ResidueEisenstein PowerSeries
  UpperHalfPlane ModularForm CongruenceSubgroup Function
open scoped MatrixGroups Topology Manifold

/-- An integral expansion of a weak principal-level form in its level's
Fourier parameter. -/
def IntegralAt (h : ℕ) (k : ℤ) (A : PowerSeries ℤ) : Prop :=
  ∃ (f : ℍ → ℂ) (w : SL(2,ℤ) → ℕ), (∀ g, 0<w g) ∧ f ∈ weakForms (Gamma h) k w ∧
    Expansion h (fun n ↦ (A.coeff n : ℂ)) f

theorem IntegralAt.mul {h : ℕ} {k l : ℤ} {A B : PowerSeries ℤ}
    (a : IntegralAt h k A) (b : IntegralAt h l B) : IntegralAt h (k+l) (A*B) := by
  obtain ⟨f,v,vp,good,ex⟩ := a
  obtain ⟨g,w,wp,good',ex'⟩ := b
  refine ⟨f*g,fun i ↦ v i*w i,fun i ↦ Nat.mul_pos (vp i) (wp i),?_,?_⟩
  · simpa only [inf_idem] using EtaWeight.weak_mul vp wp good good'
  · simpa only [PowerSeries.coeff_mul,Int.coe_castRingHom] using
      RationalTranslation.expansion_mul (Int.castRingHom ℂ) (fun n ↦ A.coeff n) (fun n ↦ B.coeff n) ex ex'

theorem IntegralAt.expand {h c : ℕ} (hh : 0<h) (hc : 0<c) {A : PowerSeries ℤ} {k : ℤ}
    (a : IntegralAt h k A) : IntegralAt (h*c) k (PowerSeries.expand c hc.ne' A) := by
  obtain ⟨f,w,wp,good,ex⟩ := a
  refine ⟨f,w,wp,⟨good.1,fun g hg ↦ good.2.1 _ (gamma_anti (dvd_mul_right h c) hg),good.2.2⟩,?_⟩
  intro z
  have inj : Injective (c*·) := fun _ _ p ↦ Nat.eq_of_mul_eq_mul_left hc p
  apply (inj.hasSum_iff (fun n h ↦ ?_)).mp
  · change HasSum (fun n : ℕ ↦ (((PowerSeries.expand c hc.ne' A).coeff (c*n)):ℂ)*Periodic.qParam (h*c:ℕ) z^(c*n)) (f z)
    simpa only [coeff_expand_mul,pow_mul,qParam_power_at_width hh hc] using ex z
  · dsimp only
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨t,eqn⟩ ↦ h ⟨t,eqn.symm⟩),Int.cast_zero,zero_mul]

theorem IntegralAt.mem_weak {N : ℕ} (hn : 0<N) {A : PowerSeries ℤ} (a : IntegralAt (2*N) 0 A) :
    seriesEmbedding (Nat.mul_pos (by decide : 0<2) hn) A ∈ R N := by
  obtain ⟨f,w,wp,good,ex⟩ := a
  let n := 2*N
  have np : 0<n := Nat.mul_pos (by decide : 0<2) hn
  let : NeZero (2*N) := ⟨np.ne'⟩
  rw [R,if_neg hn.ne']
  apply IntermediateField.subset_adjoin
  refine ⟨Gamma n,inferInstance,(by rw [width_principal]),w,wp,f,good,⟨n,np⟩,1,0,A,dvd_rfl,?_,?_⟩
  · intro z; simpa [n] using ex z
  · simp [seriesEmbedding]

private theorem neg_twelve {N : ℕ} (hn : 0<N) :
    IntegralAt (2*N) (-12) (EtaWeight.atWidth (-12) (2*N) (Nat.mul_pos (by decide) hn)) := by
  obtain ⟨_,w,_,wp,good⟩ := EtaWeight.weak (-12)
  refine ⟨_,w,wp,⟨good.1,?_,good.2.2⟩,EtaWeight.expansion (-12) (2*N) (Nat.mul_pos (by decide) hn)⟩
  intro g hg
  simpa using eta_multiple_twelve_fixed (-1) g (gamma_anti (dvd_mul_right 2 N) hg)

private theorem quotient_after_clearing {A F K : Type*} [CommRing A] [Field F] [Field K]
    [Algebra F K] (f : A →+* K) (S : IntermediateField F K) (x y c : A) (unit : IsUnit c)
    (hx : f (x*(y*y*y)*c) ∈ S) (hy : f (y*(y*y*y)*c) ∈ S) : f x / f y ∈ S := by
  by_cases hb : f y = 0
  · rw [hb, div_zero]
    exact S.zero_mem
  have hc := (unit.map f).ne_zero
  have hcube := mul_ne_zero (mul_ne_zero hb hb) hb
  simpa only [map_mul, mul_div_mul_right _ _ hc, mul_div_mul_right _ _ hcube] using S.div_mem hx hy

private theorem clear_weight_three {N : ℕ} (hn : 0 < N) {A B : PowerSeries ℤ}
    (a : IntegralAt (2*N) 3 A) (b : IntegralAt (2*N) 3 B) :
    IntegralAt (2*N) 0 (A*(B*B*B)*EtaWeight.atWidth (-12) (2*N) (Nat.mul_pos (by decide) hn)) :=
by
  have sq := IntegralAt.mul (k := 3) (l := 3) b b
  have cu := IntegralAt.mul (k := 3 + 3) (l := 3) sq b
  have num := IntegralAt.mul (k := 3) (l := 3 + 3 + 3) a cu
  have out := IntegralAt.mul (k := 3 + (3 + 3 + 3)) (l := -12) num (neg_twelve hn)
  rw [show (3 + (3 + 3 + 3) + -12 : ℤ) = 0 by decide] at out
  exact out

set_option maxHeartbeats 650000 in
/-- A quotient of two integral weight-three expansions at the same even
principal level is in R, including when the quotient has interior poles. -/
theorem weight_three_quotient_mem {N : ℕ} (hn : 0<N) {A B : PowerSeries ℤ}
    (a : IntegralAt (2*N) 3 A) (b : IntegralAt (2*N) 3 B) :
    seriesEmbedding (Nat.mul_pos (by decide : 0<2) hn) A /
      seriesEmbedding (Nat.mul_pos (by decide : 0<2) hn) B ∈ R N := by
  let hp := Nat.mul_pos (by decide : 0<2) hn
  let v := EtaWeight.atWidth (-12) (2*N) hp
  have unit : IsUnit v := IsUnit.of_mul_eq_one _ (EtaWeight.width_cancel 12 (2*N) hp)
  exact quotient_after_clearing (F := base) (K := PuiseuxAmbient) (seriesEmbedding hp) (R N)
    A B v unit ((clear_weight_three hn a b).mem_weak hn) ((clear_weight_three hn b b).mem_weak hn)

theorem normalized_integral (M : ℕ+) : IntegralAt M 3 (integerSeries M) := by
  obtain ⟨w,wp,good⟩ := exists_weakForms_of_modularForm (Γ := Gamma M) (normalized (M:ℕ))
  refine ⟨_,w,wp,good,fun z ↦ ?_⟩
  have p : (0:ℝ)<M := by exact_mod_cast M.property
  simpa only [integerSeries,coeff_mk,qExpansion_normalized] using
    ModularForm.hasSum_qExpansion (normalized (M:ℕ)) p (by simp) z

theorem mark_fourier_fraction (M D : ℕ+) (hd : 2<(D:ℕ)) :
    (generator M D hd).value.val = seriesEmbedding M.property (integerSeries M) /
      seriesEmbedding D.property (integerSeries D) := by
  have eqn (r : ℕ) (hr : 0<r) (A : PowerSeries ℤ) :
      laurentAt hr (JFourier.asLaurent ℂ (algebraMap _ IntegralFourier.K A)) = seriesEmbedding hr A := by
    rw [JFourier.asLaurent,RingHom.comp_apply,IntegralFourier.specialize_series,IsFractionRing.lift_algebraMap]
    exact laurentAt_series hr _
  rw [generator_expansion,quotientFraction,map_div₀,map_div₀,eqn,eqn]
  exact congrArg₂ (·/·) (embed_expand M.property D.property (Nat.mul_pos M.property D.property) rfl (integerSeries M))
    (embed_expand D.property M.property (Nat.mul_pos M.property D.property) (Nat.mul_comm (M:ℕ) D) (integerSeries D))

/-- All mixed prime-power marks needed to distinguish scalar signs occur in
the bounded-denominator field already at their joint principal level. -/
theorem marks_mem_weak {N : ℕ} (hn : 0<N) {x : tower}
    (hx : x ∈ principalMarks ⟨2*N,by positivity⟩) : x.val ∈ R N := by
  obtain ⟨⟨i,j⟩,rfl⟩ := hx
  let M := markLevel i
  let D := markLevel j
  obtain ⟨u,eu⟩ := i.property.2
  obtain ⟨v,ev⟩ := j.property.2
  change 2*N=(M:ℕ)*u at eu
  change 2*N=(D:ℕ)*v at ev
  let np := Nat.mul_pos (by decide : 0<2) hn
  have hu := Nat.pos_of_mul_pos_left (eu ▸ np)
  have hv := Nat.pos_of_mul_pos_left (ev ▸ np)
  have a : IntegralAt (2*N) 3 (PowerSeries.expand u hu.ne' (integerSeries M)) := eu.symm ▸
    (normalized_integral M).expand M.property hu
  have b : IntegralAt (2*N) 3 (PowerSeries.expand v hv.ne' (integerSeries D)) := ev.symm ▸
    (normalized_integral D).expand D.property hv
  change (generator M D j.property.1).value.val ∈ R N
  rw [mark_fourier_fraction M D j.property.1]
  simpa only [embed_expand M.property hu np eu,embed_expand D.property hv np ev] using
    weight_three_quotient_mem hn a b

theorem principal_le_iff_orbit {N : ℕ} (hn : 0<N) :
    M N ≤ R N ↔ ∀ x ∈ principalFixed ⟨2*N,by positivity⟩, x.val ∈ orbitTower →
      x.val ∈ Subfield.closure (algebraicConstantSeries ∪ ((R N).toSubfield : Set PuiseuxAmbient)) := by
  rw [principal_le_iff_after_constants hn]
  constructor
  · intro h x hx _; exact h ⟨x,hx,rfl⟩
  · intro h
    let m : ℕ+ := ⟨2*N,by positivity⟩
    let D := Subfield.closure (algebraicConstantSeries ∪ ((R N).toSubfield : Set PuiseuxAmbient))
    suffices sub : principalFixed m ≤ D.comap tower.subtype from fun _ ⟨x,hx,e⟩ ↦ e ▸ sub hx
    rw [principal_generation]
    apply Subfield.closure_le.mpr
    rintro x (hx|hx)
    · exact h x hx.1 hx.2
    · exact Subfield.subset_closure (Or.inr (marks_mem_weak hn hx))

end OggCES.CDT.WeakFields
