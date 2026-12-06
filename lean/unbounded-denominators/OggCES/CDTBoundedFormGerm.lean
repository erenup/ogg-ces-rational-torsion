module
public import OggCES.CDTWeakDilation

/-! A bounded form comes with its own exact complex Laurent germ. Consequently
an exceptional Fourier generator is genuinely a noncongruence weak form. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields.BoundedForm
open J0 J0.CongruenceFourier J0.TraceCongruence J0.LaurentEvaluation PowerSeries Filter Function
  UpperHalfPlane Metric ModularForm CongruenceSubgroup
open scoped Topology MatrixGroups
variable {n : ℕ} (a : BoundedForm n)

theorem exact_cusp : ∃ u : Laurent, Represents a.h a.f u ∧ embedAt a.h.property u = a.value := by
  let S := a.series.map (Int.castRingHom ℂ)
  let d : ℂ := a.d
  let F := ArchConvergence.diskSum S
  let Y (q : ℂ) := d⁻¹ * (q^a.b * F q)
  let V := HahnSeries.C d⁻¹ * PadicDisc.pack a.b S
  have sums (z : ℍ) : HasSum (fun i : ℕ ↦ S.coeff i * Periodic.qParam (a.h:ℕ) z^i)
      (d*Periodic.qParam (a.h:ℕ) z^(-a.b)*a.f z) := by
    simpa only [S,d,coeff_map,Int.coe_castRingHom] using a.sums z
  let z₀ : ℍ := ⟨Complex.I,by simp⟩
  let q₀ := Periodic.qParam (a.h:ℕ) z₀
  have conv : ArchConvergence.Converges S := by
    refine ⟨‖q₀‖,norm_pos_iff.mpr (Periodic.qParam_ne_zero _),?_⟩
    let _ : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
    change Summable (fun i ↦ ‖S.coeff i‖ * ‖q₀‖^i)
    simpa [q₀] using (sums z₀).summable.norm
  obtain ⟨r,hr,an,ev⟩ := ArchConvergence.analytic_sum conv
  have ym : MeromorphicAt Y 0 := (MeromorphicAt.const d⁻¹ _).mul
    ((analyticAt_id.meromorphicAt.zpow a.b).mul (an 0 (mem_ball_self hr)).meromorphicAt)
  have val (z : ℍ) : a.f z = Y (Periodic.qParam (a.h:ℕ) z) := by
    change _ = d⁻¹*(_ * ∑' i : ℕ, S.coeff i * Periodic.qParam (a.h:ℕ) z^i)
    rw [(sums z).tsum_eq,zpow_neg]
    have nd : d≠0 := by dsimp only [d]; exact_mod_cast a.d.property.ne'
    field_simp [nd,Periodic.qParam_ne_zero]
  have evaluate : CuspEval V Y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr)] with q nq small
    exact (eval_C d⁻¹ q).mul (show q≠0 from nq)
      (PadicDisc.pack_eval (show q≠0 from nq) (ev q (mem_ball_zero_iff.mp small)))
  have alg (i : ℤ) : IsAlgebraic ℚ (V.coeff i) := by
    rw [show V = HahnSeries.C d⁻¹ * PadicDisc.pack a.b S from rfl,HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul,smul_eq_mul,PadicDisc.pack,HahnSeries.coeff_single_mul,one_mul]
    apply IsAlgebraic.mul
    · exact (isAlgebraic_natCast (a.d:ℕ) : IsAlgebraic ℚ d).inv
    · change IsAlgebraic ℚ ((S : LaurentSeries ℂ).coeff (i-a.b))
      rw [PowerSeries.coeff_coe]
      split
      · exact isAlgebraic_zero
      · simp only [S,coeff_map,Int.coe_castRingHom]; exact isAlgebraic_intCast _
  obtain ⟨u,rep⟩ := represents_of_arithmetic_laurent a.h.property ⟨Y,ym,val⟩ val evaluate alg
  obtain ⟨G,_,vg,eg⟩ := rep.evaluates
  have same : classicalLaurent u = V := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    have common := cusp_parameter_agree a.h.property (fun z ↦ (vg z).symm.trans (val z))
    filter_upwards [eg,evaluate,common] with q g y c
    simpa only [c,sub_self] using g.sub y
  refine ⟨u,rep,?_⟩
  rw [← laurentAt_classical,same,show V = HahnSeries.C d⁻¹ * PadicDisc.pack a.b S from rfl,map_mul,laurentAt_C]
  have pack : PadicDisc.pack a.b S = classicalLaurent (laurent a.b 1 S) := by
    rw [classicalLaurent_germ,map_one,one_mul]
  rw [pack,laurentAt_classical,laurent,map_mul,map_zpow₀,embed_series,embed_series,map_one,one_mul]
  simp only [value,d,S,map_inv₀,map_natCast]
  ring

theorem value_in_tower_of_congruent (con : a.f ∈ congruence 0) : a.value ∈ tower := by
  obtain ⟨u,rep,eqn⟩ := a.exact_cusp
  have mod : IsCongruenceMeromorphicFunction a.f := ⟨con,fun z ↦
    ((UpperHalfPlane.mdifferentiable_iff.mp a.modular.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt,
    fun g ↦ ⟨a.cusp g,a.positive g,a.modular.2.2 g⟩⟩
  exact eqn ▸ (⟨a.h,a.f,mod,u,rep⟩ : TowerGenerator).value.property

theorem noncongruence_of_exception {N : ℕ} (hn : 0<N) (a : BoundedForm (2*N)) (exc : a.value ∉ M N) :
    a.f ∉ congruence 0 := by
  intro con
  apply exc
  apply weak_inter_tower_le hn
  constructor
  · rw [R,ite_eq_right hn.ne']; exact IntermediateField.subset_adjoin _ _ a.value_generator
  · exact a.value_in_tower_of_congruent con

end OggCES.CDT.WeakFields.BoundedForm
