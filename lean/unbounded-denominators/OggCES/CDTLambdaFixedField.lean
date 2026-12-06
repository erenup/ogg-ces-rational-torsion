module
public import OggCES.CDTLambdaJ
public import OggCES.LevelOneTowerFixedField
public import OggCES.CDTLambdaLevelTwo
public import OggCES.GammaZeroTowerFixedField

/-! The actual congruence Fourier field of Γ(2) is generated, over level one,
by the arithmetic Fourier expansion of the Legendre lambda. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate
open UpperHalfPlane Matrix Function Filter ModularForm TraceCongruence CongruenceFourier PowerSeries
open scoped Topology Manifold MatrixGroups

private def chart (v : Label) (q : ℂ) : ℂ :=
  if v=markZero then 0 else if v=markOne then 1 else 16*coordinate q

private theorem chart_regular (v : Label) : AnalyticAt ℂ (chart v) 0 := by
  change AnalyticAt ℂ (fun q : ℂ ↦ if v=markZero then 0 else if v=markOne then 1 else 16*coordinate q) 0
  by_cases e : v=markZero
  · simp [e,analyticAt_const]
  by_cases f : v=markOne
  · simp [f,show markOne ≠ markZero by decide,analyticAt_const]
  simp only [e,f,reduceIte]
  exact (analyticAt_const (v := (16:ℂ))).mul analytic_coordinate

private theorem chart_values (v : Label) (z : ℍ) : chart v (Periodic.qParam 2 z) = entry v z := by
  have h := (div_eq_iff (by norm_num : (16:ℂ) ≠ 0)).mp (lambda_qParam z)
  simp only [entry,chart,h,mul_comm _ (16:ℂ)]

/-- Every translate has a meromorphic expansion already at width two. -/
theorem meromorphic_at_cusp (g : SL(2,ℤ)) : MeromorphicInParameter 2 (lambda ∣[(0:ℤ)] g) := by
  let m := SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g⁻¹
  let u := chart (m • markLambda)
  let v := chart (m • markZero)
  let w := chart (m • markOne)
  refine ⟨(u-v)/(w-v),((chart_regular _).sub (chart_regular _)).meromorphicAt.div
    ((chart_regular _).sub (chart_regular _)).meromorphicAt,fun z ↦ ?_⟩
  obtain ⟨a,b,na,act⟩ := transforms_marks g⁻¹ (g • z)
  simp only [inv_smul_smul] at act
  have e0 := act markZero (by decide)
  have e1 := act markOne (by decide)
  have eL := act markLambda (by decide)
  simp only [entry_zero,entry_one,entry_lambda,mul_zero,zero_add,mul_one] at e0 e1 eL
  simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,Pi.div_apply,Pi.sub_apply,u,v,w,
    show ((2:ℕ):ℝ) = 2 by norm_num,chart_values,m,e0,e1,eL,add_sub_cancel_right]
  field_simp

theorem lambda_modular : IsCongruenceMeromorphicFunction lambda := by
  refine ⟨⟨2,by decide,fun g hg ↦ ?_⟩, fun z ↦ ?_, fun g ↦ ⟨2,by decide,meromorphic_at_cusp g⟩⟩
  · ext z
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using lambda_gamma_two hg z
  · exact ((UpperHalfPlane.mdifferentiable_iff.mp holomorphic_lambda).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt

/-- The actual generator, with its ordinary integral width-two expansion. -/
def lambdaGenerator : TowerGenerator where
  width := 2
  f := lambda
  modular := lambda_modular
  fourier := laurent 1 16 (taylorAtZero (etaUnitAtZero 4 exponents))
  represents := by
    let Y (q : ℂ) := 16*coordinate q
    refine ⟨Y,etaUnitAtZero 4 exponents,1,16,fun z ↦ ?_,analyticAt_etaUnitAtZero ..,
      etaUnitAtZero_zero ..,.of_forall (fun q ↦ ?_),fun n ↦ ?_,rfl⟩
    · have e := (div_eq_iff (by norm_num : (16:ℂ) ≠ 0)).mp (lambda_qParam z)
      simpa [Y,mul_comm _ (16:ℂ)] using e
    · simp [Y,coordinate,mul_assoc,mul_left_comm]
    · rw [taylor_etaUnitAtZero_eq_eulerProduct,coeff_map,Int.coe_castRingHom]
      simpa only [Int.cast_mul, Int.cast_ofNat] using (isIntegral_intCast (R := ℚ) (16 * (EulerRoot.product (fun i ↦ etaExponent 4 exponents (i+1))).coeff n)).isAlgebraic (A := ℂ)

private theorem equality_of_holomorphic_generators (i j : TowerGenerator)
    (ai : MDiff i.f) (aj : MDiff j.f) (e : i.value = j.value) : i.f = j.f := by
  let s : Fin 2 → TowerGenerator := ![i,j]
  let P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0-MvPolynomial.X 1
  have rel : MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun k ↦ (s k).value) P = 0 := by
    simpa [s,P] using sub_eq_zero.mpr e
  have van := (TowerGenerator.relation_order_iff s P).mp rel
  funext z
  have ev := meromorphicOrderAt_eq_top_iff.mp (van z)
  have germ : (fun t : ℂ ↦ i.f (ofComplex t)-j.f (ofComplex t)) =ᶠ[𝓝[≠] (z:ℂ)] 0 := by
    change ∀ᶠ t : ℂ in 𝓝[≠] (z:ℂ), i.f (ofComplex t)-j.f (ofComplex t)=0
    simpa [s,P,Function.comp_def] using ev
  have cont {F : ℍ → ℂ} (hf : MDiff F) : ContinuousAt (F ∘ ofComplex) (z:ℂ) :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).continuousAt
  have atz := tendsto_nhds_unique_of_eventuallyEq ((cont ai).sub (cont aj)).continuousWithinAt
    (tendsto_const_nhds (x := (0:ℂ))) germ
  simpa using sub_eq_zero.mp atz

theorem lambda_tower_fixed_iff (g : SL(2,ℤ)) :
    modularSlash g lambdaGenerator.value = lambdaGenerator.value ↔ g ∈ CongruenceSubgroup.Gamma 2 := by
  rw [modularSlash_value,← lambda_fixed_iff]
  have f : (lambdaGenerator.slash g).f = fun z : ℍ ↦ lambda (g • z) := by
    funext z; simp [TowerGenerator.slash_f,SL_slash_apply,lambdaGenerator]
  constructor
  · intro e
    have hol : MDiff (lambdaGenerator.slash g).f := by
      rw [f]; exact holomorphic_lambda.comp (mdifferentiable_smul (g := g)
        (by change 0 < ((SpecialLinearGroup.mapGL ℝ g).det:ℝ); simp))
    have eq := equality_of_holomorphic_generators _ _ hol holomorphic_lambda e
    intro z
    rw [← show (lambdaGenerator.slash g).f z = lambda (g • z) from congrFun f z]
    exact congrFun eq z
  · intro fixed
    apply TowerGenerator.value_eq_of_function_eq
    funext z
    exact (congrFun f z).trans (fixed z)

/-- In the actual arithmetic tower, the Γ(2) fixed field is generated by
the level-one fixed field and the single Laurent series for lambda. -/
theorem gamma_two_fixed_field :
    slashFixed (CongruenceSubgroup.Gamma 2) =
      Subfield.closure ((slashFixed ⊤ : Set tower) ∪ {lambdaGenerator.value}) := by
  let a := lambdaGenerator.value
  have stab : FiniteOrbit.stabilizer modularGroupAction a = CongruenceSubgroup.Gamma 2 := by
    ext g
    change modularSlash g⁻¹ lambdaGenerator.value = _ ↔ _
    rw [lambda_tower_fixed_iff,Subgroup.inv_mem_iff]
  simpa only [stab,finiteOrbit_fixed_eq] using
    FiniteOrbit.fixed_stabilizer modularGroupAction a (modularGroupAction_finite_orbit a)

/-- The classical Legendre equation also holds between the arithmetic
elements in the common Fourier field. -/
theorem jValue_lambda : jValue = 256*(1-lambdaGenerator.value+lambdaGenerator.value^2)^3 /
    (lambdaGenerator.value^2*(1-lambdaGenerator.value)^2) := by
  let u := lambdaGenerator.value
  have fail : ModularGroup.T ∉ CongruenceSubgroup.Gamma 2 := by rw [CongruenceSubgroup.Gamma_mem]; decide
  have nz : u ≠ 0 := fun h ↦ fail ((lambda_tower_fixed_iff ModularGroup.T).mp (by change modularSlash _ u=u; simp [h]))
  have no : u ≠ 1 := fun h ↦ fail ((lambda_tower_fixed_iff ModularGroup.T).mp (by change modularSlash _ u=u; simp [h]))
  let i := dilatedJGenerator 1 one_pos
  let v : Fin 2 → TowerGenerator := ![i,lambdaGenerator]
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let P := x*y^2*(1-y)^2-256*(1-y+y^2)^3
  have val : ∀ t : ℍ, MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (v k).f t) P = 0 := by
    intro t
    have e := (div_eq_iff (mul_ne_zero (pow_ne_zero _ (lambda_ne_zero t))
      (pow_ne_zero _ (sub_ne_zero.mpr (lambda_ne_one t).symm)))).mp (legendreJ_lambda t)
    have z : dilatePoint 1 one_pos t=t := by ext; simp [dilatePoint]
    simp [P,x,y,v,i,dilatedJGenerator,lambdaGenerator,z]
    linear_combination -e
  have relation := (TowerGenerator.relation_order_iff v P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun t ↦ val (ofComplex t))
  change jValue = 256*(1-u+u^2)^3/(u^2*(1-u)^2)
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ (sub_ne_zero.mpr no.symm)))).mpr
  simpa [P,x,y,v,i,u,jValue,sub_eq_zero,mul_assoc] using relation

/-- Over the algebraic constants the complete principal level-two fixed
field is the rational field generated by the actual lambda Laurent series. -/
theorem gamma_two_field_over_constants :
    (slashFixed (CongruenceSubgroup.Gamma 2)).map tower.subtype =
      Subfield.closure ((Set.range fun c : algebraicConstants ↦ HahnSeries.C (c:ℂ)) ∪
        {lambdaGenerator.value.val}) := by
  let C : Set PuiseuxAmbient := Set.range fun c : algebraicConstants ↦ HahnSeries.C (c:ℂ)
  let x := lambdaGenerator.value.val
  let K := Subfield.closure (C ∪ {x})
  have xm : x ∈ K := Subfield.subset_closure (Or.inr rfl)
  have jm : jValue.val ∈ K := by
    rw [jValue_lambda]
    change (256 : PuiseuxAmbient)*(1-x+x^2)^3/(x^2*(1-x)^2) ∈ K
    exact K.div_mem (K.mul_mem ((256:K).property) (K.pow_mem (K.add_mem (K.sub_mem K.one_mem xm) (K.pow_mem xm _)) _))
      (K.mul_mem (K.pow_mem xm _) (K.pow_mem (K.sub_mem K.one_mem xm) _))
  rw [gamma_two_fixed_field, RingHom.map_field_closure, Set.image_union, Set.image_singleton]
  change Subfield.closure (((slashFixed ⊤).map tower.subtype : Set _) ∪ {x}) = K
  rw [levelOne_fixed_field,algebraicJField]
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro t (ht | rfl)
    · apply (show Subfield.closure (C ∪ {jValue.val}) ≤ K from Subfield.closure_le.mpr ?_) ht
      rintro _ (hc | rfl)
      · exact Subfield.subset_closure (Or.inl hc)
      · exact jm
    · exact xm
  · apply Subfield.closure_le.mpr
    rintro t (hc|rfl)
    · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hc)))
    · exact Subfield.subset_closure (Or.inr rfl)

end OggCES.J0.CDTLambdaCoordinate
