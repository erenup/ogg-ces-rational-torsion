module

public import OggCES.ResidueEisenstein
public import OggCES.ArithmeticOrbitTower

@[expose] public section
noncomputable section

namespace OggCES.J0.ResidueEisenstein

open CongruenceFourier UpperHalfPlane ModularForm TraceCongruence LaurentEvaluation PowerSeries
  Filter Function Matrix CongruenceSubgroup
open scoped MatrixGroups Topology

def integerSeries (M : ℕ) : PowerSeries ℤ := PowerSeries.mk (coefficient M)

private theorem cusp_model (M r : ℕ+) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ z : ℍ, normalized (M:ℕ) z = A (Periodic.qParam ((M:ℕ)*r:ℕ) z)) ∧
      taylorAtZero A = map (Int.castRingHom ℂ) (expand (r:ℕ) r.property.ne' (integerSeries M)) := by
  let F := normalized (M:ℕ)
  let C := cuspFunction (M:ℝ) F
  have hp : 0 < (M:ℝ) := by exact_mod_cast M.property
  have hh : (M:ℝ) ∈ (Gamma M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have hC : AnalyticAt ℂ C 0 := ModularFormClass.analyticAt_cuspFunction_zero F hp hh
  let A := fun q : ℂ ↦ C (q^(r:ℕ))
  have tC : taylorAtZero C = map (Int.castRingHom ℂ) (integerSeries M) := by
    ext n
    exact (show (taylorAtZero C).coeff n = (qExpansion (M:ℝ) F).coeff n by simp [C,taylorAtZero,qExpansion_coeff]).trans
      (by simpa [F,integerSeries] using qExpansion_normalized (M:ℕ) n)
  refine ⟨A,hC.comp_of_eq (analyticAt_id.pow (r:ℕ)) (zero_pow r.property.ne'),fun z ↦ ?_,?_⟩
  · have par : Periodic.qParam ((M:ℕ)*r:ℕ) z ^ (r:ℕ) = Periodic.qParam (M:ℝ) z := by
      simp only [Periodic.qParam,← Complex.exp_natCast_mul,Complex.ofReal_natCast]
      congr 1
      push_cast
      field_simp
    change F z = C _
    rw [par]
    exact (eq_cuspFunction z hp.ne' (SlashInvariantFormClass.periodic_comp_ofComplex F hh)).symm
  · rw [show taylorAtZero A = _ from PadicDisc.taylor_at_power hC r.property.ne',tC]
    exact (PowerSeries.map_expand _ _ _ _).symm

private lemma analytic_eval {A : ℂ → ℂ} (h : AnalyticAt ℂ A 0) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates ((taylorAtZero A : PowerSeries ℂ) : LaurentSeries ℂ) q (A q) := by
  filter_upwards [PadicDisc.taylor_eval h,self_mem_nhdsWithin] with q eq nq
  simpa [PadicDisc.pack] using PadicDisc.pack_eval (b := 0) (show q ≠ 0 from nq) eq

private lemma quotient_rep {w : ℕ} (hw : 0 < w) {f : ℍ → ℂ} {A B : ℂ → ℂ}
    (ha : AnalyticAt ℂ A 0) (hb : AnalyticAt ℂ B 0)
    (val : ∀ z : ℍ, f z = A (Periodic.qParam w z) / B (Periodic.qParam w z))
    (a b : PowerSeries ℤ) (bne : b ≠ 0)
    (sa : taylorAtZero A = map (Int.castRingHom ℂ) a)
    (sb : taylorAtZero B = map (Int.castRingHom ℂ) b) :
    let t := algebraMap _ IntegralFourier.K a / algebraMap (PowerSeries ℤ) IntegralFourier.K b
    ∃ x : Laurent, Represents w f x ∧ classicalLaurent x = JFourier.asLaurent ℂ t := by
  let t := algebraMap _ IntegralFourier.K a / algebraMap (PowerSeries ℤ) IntegralFourier.K b
  let Y := fun q ↦ A q / B q
  have mY : MeromorphicAt Y 0 := ha.meromorphicAt.div hb.meromorphicAt
  let L := JFourier.asLaurent ℂ t
  have yn (z : ℍ) : f z = Y (Periodic.qParam w z) := val z
  have eb := analytic_eval hb
  have ea := analytic_eval ha
  have nb : (taylorAtZero B : LaurentSeries ℂ) ≠ 0 := by
    rw [sb]
    exact fun e ↦ bne (PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (HahnSeries.ofPowerSeries_injective (R:=ℂ) (Γ:=ℤ) (by simpa using e)))
  have bn : ∀ᶠ q : ℂ in 𝓝[≠] 0, B q ≠ 0 := by
    apply hb.meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro eqn
    apply nb
    apply eq_zero_of_zero_germ
    filter_upwards [eb,eqn] with q v e
    exact (show B q = 0 from e) ▸ v
  have frac : L = (taylorAtZero A : LaurentSeries ℂ)/(taylorAtZero B : LaurentSeries ℂ) := by
    simp [L,t,JFourier.asLaurent,sa,sb,IsFractionRing.lift_algebraMap]
  obtain ⟨e,V,hV,fac⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp mY
  let u := PadicDisc.pack e (taylorAtZero V)
  have eval : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q) := by
    filter_upwards [fac, PadicDisc.taylor_eval hV,self_mem_nhdsWithin] with q eqn tv nq
    simpa only [u,eqn,sub_zero,smul_eq_mul] using PadicDisc.pack_eval (b:=e) nq tv
  have cross : u * (taylorAtZero B : LaurentSeries ℂ) = (taylorAtZero A : LaurentSeries ℂ) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [eval,eb,ea,bn,self_mem_nhdsWithin] with q eqn bq aq bpos nq
    simpa only [Y,div_mul_cancel₀ _ bpos,sub_self] using (eqn.mul nq bq).sub aq
  have same : u = L := frac ▸ (eq_div_iff nb).mpr cross
  rw [same] at eval
  have alg (i : ℤ) : IsAlgebraic ℚ (L.coeff i) := by
    rw [show L = _ from (FourierBaseChange.coefficients_asLaurent ℂ t).symm,
      FourierBaseChange.coefficients_apply]
    exact isAlgebraic_algebraMap _
  obtain ⟨x,rep⟩ := represents_of_arithmetic_laurent hw ⟨Y,mY,yn⟩ yn eval alg
  obtain ⟨G,_,vg,eg⟩ := rep.evaluates
  refine ⟨x,rep,sub_eq_zero.mp (eq_zero_of_zero_germ _ ?_)⟩
  filter_upwards [eval,eg,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q eqn eqg nq hq
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one hp (mem_ball_zero_iff.mp hq) nq
  let z := ofComplex (Periodic.invQParam w q)
  have qz : Periodic.qParam w z = q := by
    simpa [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hp.ne' nq
  have gf : G q = Y q := by simpa only [qz] using (vg z).symm.trans (yn z)
  simpa only [gf,sub_self] using eqg.sub eqn

/-- An explicit rational Laurent fraction at width M*D. -/
def quotientFraction (M D : ℕ+) : IntegralFourier.K :=
  algebraMap _ IntegralFourier.K (expand (D:ℕ) D.property.ne' (integerSeries M)) /
    algebraMap _ IntegralFourier.K (expand (M:ℕ) M.property.ne' (integerSeries D))

def quotientFunction (M D : ℕ+) : ℍ → ℂ :=
  (normalized (M:ℕ) : ℍ → ℂ) / (normalized (D:ℕ) : ℍ → ℂ)

theorem quotient_coordinate (M D : ℕ+) (hD : 2 < (D:ℕ)) :
    ∃ i : TowerGenerator, i.f = quotientFunction M D ∧
      i.value.val = laurentAt (Nat.mul_pos M.property D.property) (JFourier.asLaurent ℂ (quotientFraction M D)) := by
  obtain ⟨A,ha,va,sa⟩ := cusp_model M D
  obtain ⟨B,hb,vb,sb⟩ := cusp_model D M
  let a := expand (D:ℕ) D.property.ne' (integerSeries M)
  let b := expand (M:ℕ) M.property.ne' (integerSeries D)
  have bn : b ≠ 0 := by
    apply (map_ne_zero_iff _ (Weierstrass.inj_expand (M:ℕ) M.property.ne')).mpr
    intro h
    have e := congrArg (fun S : PowerSeries ℤ ↦ S.coeff 1) h
    simp [integerSeries,coefficient_one (D:ℕ) hD] at e
  have hw := Nat.mul_pos M.property D.property
  obtain ⟨x,rep,hx⟩ := quotient_rep hw ha hb (f:=quotientFunction M D) (fun z ↦ by
    change normalized (M:ℕ) z / normalized (D:ℕ) z = _
    rw [va z,vb z,Nat.mul_comm (D:ℕ) (M:ℕ)]
    rfl) a b bn sa sb
  obtain ⟨w,wp,hf⟩ := exists_weakForms_of_modularForm (Γ:=Gamma M) (normalized (M:ℕ))
  obtain ⟨v,vp,hg⟩ := exists_weakForms_of_modularForm (Γ:=Gamma D) (normalized (D:ℕ))
  have cg (n : ℕ+) := congruence_of_modularForm (Γ:=Gamma n) ⟨n,n.property.ne',le_rfl⟩ (normalized (n:ℕ))
  let i : TowerGenerator := ⟨⟨M*D,hw⟩,quotientFunction M D,
    isCongruenceMeromorphicFunction_div wp vp hf hg (cg M) (cg D),x,rep⟩
  exact ⟨i,rfl,(laurentAt_classical hw x).symm.trans (congrArg (laurentAt hw) hx)⟩


/-- A specific tower generator, with its explicit rational expansion. -/
def generator (M D : ℕ+) (hD : 2 < (D:ℕ)) : TowerGenerator := (quotient_coordinate M D hD).choose

theorem generator_function (M D : ℕ+) (hD : 2 < (D:ℕ)) :
    (generator M D hD).f = quotientFunction M D := (quotient_coordinate M D hD).choose_spec.1

theorem generator_expansion (M D : ℕ+) (hD : 2 < (D:ℕ)) :
    (generator M D hD).value.val =
      laurentAt (Nat.mul_pos M.property D.property) (JFourier.asLaurent ℂ (quotientFraction M D)) :=
  (quotient_coordinate M D hD).choose_spec.2

/-- Every coefficient automorphism fixes this coordinate. -/
theorem generator_galois (M D : ℕ+) (hD : 2 < (D:ℕ)) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (generator M D hD).value.val = (generator M D hD).value.val := by
  rw [generator_expansion,laurentAt_galois,← FourierBaseChange.coefficients_asLaurent,
    FourierGalois.act_rational]

private theorem marked_ne (M D : ℕ+) (h : 2 < (M:ℕ)) :
    expand (D:ℕ) D.property.ne' (integerSeries M) ≠ 0 := by
  apply (map_ne_zero_iff _ (Weierstrass.inj_expand (D:ℕ) D.property.ne')).mpr
  intro e
  have f := congrArg (fun S : PowerSeries ℤ ↦ S.coeff 1) e
  simp [integerSeries,coefficient_one (M:ℕ) h] at f

theorem generator_ne_zero (M D : ℕ+) (hM : 2 < (M:ℕ)) (hD : 2 < (D:ℕ)) :
    (generator M D hD).value ≠ 0 := by
  intro e
  have zero := congrArg Subtype.val e
  rw [generator_expansion] at zero
  have nz : quotientFraction M D ≠ 0 := div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℤ) IntegralFourier.K)).mpr (marked_ne M D hM))
    ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℤ) IntegralFourier.K)).mpr (marked_ne D M hD))
  exact ((map_ne_zero _).mpr ((map_ne_zero _).mpr nz)) zero

private theorem normalized_scalar (M : ℕ+) (g : SL(2,ℤ)) (s : ℤˣ)
    (eq : ((SpecialLinearGroup.map (Int.castRingHom (ZMod M))) g).val = (s:ℤ) • 1) :
    (normalized (M:ℕ) : ℍ → ℂ) ∣[(3:ℤ)] g =
      ((s:ℤ):ℂ) • (normalized (M:ℕ) : ℍ → ℂ) := by
  change (((scale (M:ℕ))⁻¹:ℂ) • series (![1,0] : Fin 2 → ZMod M)) ∣[(3:ℤ)] g = _
  rw [SL_smul_slash,slash]
  change ((scale (M:ℕ))⁻¹:ℂ) • series ((![1,0] : Fin 2 → ZMod M) ᵥ* ((SpecialLinearGroup.map (Int.castRingHom (ZMod M))) g).val) = _
  rw [eq]
  rcases Int.units_eq_one_or s with e|e <;> subst s
  · simp
    rfl
  · have opp := opposite (M:ℕ) (![1,0] : Fin 2 → ZMod M)
    have ha : -(![1,0] : Fin 2 → ZMod M) = ![-1,0] := by ext i; fin_cases i <;> simp
    rw [ha] at opp
    simp [vecMul_neg,vecMul_one,opp]
    rfl

/-- The quotient detects the relative signs on its two marked residue classes. -/
theorem function_scalar (M D : ℕ+) (g : SL(2,ℤ)) (s t : ℤˣ)
    (hm : ((SpecialLinearGroup.map (Int.castRingHom (ZMod M))) g).val = (s:ℤ) • 1)
    (hd : ((SpecialLinearGroup.map (Int.castRingHom (ZMod D))) g).val = (t:ℤ) • 1) :
    quotientFunction M D ∣[(0:ℤ)] g = (((s*t:ℤˣ):ℤ):ℂ) • quotientFunction M D := by
  rw [quotientFunction,show (0:ℤ) = 3-3 by decide,div_slash_SL2,normalized_scalar M g s hm,normalized_scalar D g t hd]
  ext z
  rcases Int.units_eq_one_or s with e|e <;> rcases Int.units_eq_one_or t with h|h <;>
    subst_vars <;> simp [div_neg,neg_div]

private theorem value_scalar {i j : TowerGenerator} (s : ℤ) (e : i.f = (s:ℂ) • j.f) :
    i.value = (s:tower)*j.value := by
  let v : Fin 2 → TowerGenerator := ![i,j]
  let P : MvPolynomial (Fin 2) ℤ := .X 0 - .C s * .X 1
  have val (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (v k).f z) P = 0 := by
    simp only [P,v,map_sub,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C]
    simp [e]
  have rel := (TowerGenerator.relation_order_iff v P).mpr (fun z ↦ by
    change meromorphicOrderAt ((fun t : ℍ ↦ MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (v k).f t) P) ∘ ofComplex) (z:ℂ) = ⊤
    simp only [val]
    exact meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl))
  apply sub_eq_zero.mp
  simp only [P,v,map_sub,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C] at rel
  simpa using rel

/-- The modular automorphism of the actual tower acts by the product of the two signs. -/
theorem generator_scalar (M D : ℕ+) (hD : 2 < (D:ℕ)) (g : SL(2,ℤ)) (s t : ℤˣ)
    (hm : ((SpecialLinearGroup.map (Int.castRingHom (ZMod M))) g).val = (s:ℤ) • 1)
    (hd : ((SpecialLinearGroup.map (Int.castRingHom (ZMod D))) g).val = (t:ℤ) • 1) :
    modularSlash g (generator M D hD).value = (((s*t:ℤˣ):ℤ):tower) * (generator M D hD).value := by
  rw [modularSlash_value]
  apply value_scalar
  rw [TowerGenerator.slash_f,generator_function]
  exact function_scalar M D g s t hm hd

end OggCES.J0.ResidueEisenstein
