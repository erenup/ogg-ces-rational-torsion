module

public import OggCES.TowerConstants
public import OggCES.ArithmeticOrbitTower

/-! Every element of the closure used to define the Fourier tower has an
actual meromorphic modular representative with the specified series. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Filter Function UpperHalfPlane TraceCongruence ModularForm LaurentEvaluation
open scoped MatrixGroups Topology

abbrev CuspEval (u : LaurentSeries ℂ) (Y : ℂ → ℂ) :=
  ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)

private theorem eval_unique {u v : LaurentSeries ℂ} {Y Z : ℂ → ℂ}
    (hu : CuspEval u Y) (hv : CuspEval v Z) (eqn : Y =ᶠ[𝓝[≠] 0] Z) : u = v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_zero_germ
  filter_upwards [hu,hv,eqn] with q h k e
  simpa only [e,sub_self] using h.sub k

private theorem exists_eval {Y : ℂ → ℂ} (h : MeromorphicAt Y 0) : ∃ u, CuspEval u Y := by
  obtain ⟨b,V,hol,fac⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp h
  refine ⟨PadicDisc.pack b (taylorAtZero V), ?_⟩
  filter_upwards [self_mem_nhdsWithin,fac,PadicDisc.taylor_eval hol] with q nq e s
  simpa only [e,sub_zero,smul_eq_mul] using PadicDisc.pack_eval (b := b) (show q ≠ 0 from nq) s

theorem eval_inv {u : LaurentSeries ℂ} {Y : ℂ → ℂ} (h : MeromorphicAt Y 0)
    (ev : CuspEval u Y) : CuspEval u⁻¹ Y⁻¹ := by
  by_cases z : u = 0
  · subst u
    filter_upwards [ev] with q eqn
    have zero : Y q = 0 := eqn.unique (by simp)
    simpa [zero] using eval_C 0 q
  have nz : ∀ᶠ q in 𝓝[≠] (0:ℂ), Y q ≠ 0 := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h).mp
    intro top
    exact z (eq_zero_of_zero_germ _ (by
      filter_upwards [ev,meromorphicOrderAt_eq_top_iff.mp top] with q a b
      simpa only [b] using a))
  obtain ⟨v,e⟩ := exists_eval h.inv
  have one : u*v = 1 := by
    apply eval_unique (Y := Y*Y⁻¹) (Z := 1)
    · filter_upwards [ev,e,self_mem_nhdsWithin] with q eqn a nq
      exact eqn.mul (show q ≠ 0 from nq) a
    · exact Eventually.of_forall fun q ↦ by simpa using eval_C 1 q
    · filter_upwards [nz] with q neq
      simp [neq]
  have id : u⁻¹ = v := by field_simp [z]; simpa only [mul_comm] using one.symm
  rwa [id]

theorem modular_binary (op : ℂ → ℂ → ℂ)
    (reg : ∀ {Y Z : ℂ → ℂ} {q : ℂ}, MeromorphicAt Y q → MeromorphicAt Z q → MeromorphicAt (fun t ↦ op (Y t) (Z t)) q)
    {f g : ℍ → ℂ} (hf : IsCongruenceMeromorphicFunction f) (hg : IsCongruenceMeromorphicFunction g) :
    IsCongruenceMeromorphicFunction (fun z ↦ op (f z) (g z)) := by
  obtain ⟨⟨a,ap,ha⟩, ma, ca⟩ := hf
  obtain ⟨⟨b,bp,hb⟩, mb, cb⟩ := hg
  refine ⟨⟨a*b,Nat.mul_pos ap bp,fun γ hγ ↦ ?_⟩,fun z ↦ reg (ma z) (mb z),fun γ ↦ ?_⟩
  · ext z
    have e := congrFun (ha γ (gamma_anti (dvd_mul_right a b) hγ)) z
    have e' := congrFun (hb γ (gamma_anti (dvd_mul_left b a) hγ)) z
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrArg₂ op e e'
  · obtain ⟨r,hr,mr⟩ := ca γ
    obtain ⟨s,hs,ms⟩ := cb γ
    have pos := Nat.mul_pos hr hs
    obtain ⟨Y,ym,y⟩ := mr.of_dvd pos (dvd_mul_right r s)
    obtain ⟨Z,zm,v⟩ := ms.of_dvd pos (dvd_mul_left s r)
    exact ⟨r*s,pos,fun q ↦ op (Y q) (Z q),reg ym zm,fun z ↦ by
      simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrArg₂ op (y z) (v z)⟩

private theorem modular_unary (op : ℂ → ℂ)
    (reg : ∀ {Y : ℂ → ℂ} {q : ℂ}, MeromorphicAt Y q → MeromorphicAt (op ∘ Y) q)
    {f : ℍ → ℂ} (hf : IsCongruenceMeromorphicFunction f) : IsCongruenceMeromorphicFunction (op ∘ f) := by
  obtain ⟨⟨a,pos,ha⟩,ma,ca⟩ := hf
  refine ⟨⟨a,pos,fun γ hγ ↦ ?_⟩, fun z ↦ reg (ma z), fun γ ↦ ?_⟩
  · ext z
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one,comp_apply] using congrArg op (congrFun (ha γ hγ) z)
  · obtain ⟨r,hr,Y,ym,y⟩ := ca γ
    exact ⟨r,hr,op ∘ Y,reg ym,fun z ↦ by
      simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one,comp_apply] using congrArg op (y z)⟩

private def Realized (w : ℕ) (x : Laurent) : Prop :=
  ∃ (f : ℍ → ℂ) (Y : ℂ → ℂ), IsCongruenceMeromorphicFunction f ∧ MeromorphicAt Y 0 ∧
    (∀ z : ℍ, f z = Y (Periodic.qParam w z)) ∧ CuspEval (classicalLaurent x) Y

private theorem field_realized {w : ℕ} {x : Laurent} (mem : x ∈ fieldAtWidth w) : Realized w x := by
  induction mem using Subfield.closure_induction with
  | mem x h =>
    obtain ⟨f,hf,rep⟩ := h
    obtain ⟨Y,mY,hY,e⟩ := rep.evaluates
    exact ⟨f,Y,hf,mY,hY,e⟩
  | one =>
    refine ⟨1,1,?_,MeromorphicAt.const 1 _,fun _ ↦ rfl,?_⟩
    · exact (constantGenerator 1).modular
    · exact Eventually.of_forall fun q ↦ by simpa using eval_C 1 q
  | add x y hx hy a b =>
    obtain ⟨f,F,s,h,eqn,ev⟩ := a
    obtain ⟨g,G,s',h',eqn',ev'⟩ := b
    refine ⟨f+g,F+G,modular_binary (·+·) (fun h k ↦ h.add k) s s', h.add h',fun z ↦ congrArg₂ (·+·) (eqn z) (eqn' z),?_⟩
    filter_upwards [ev,ev'] with q h₁ h₂
    simpa only [map_add,Pi.add_apply] using h₁.add h₂
  | mul x y hx hy a b =>
    obtain ⟨f,F,s,h,eqn,ev⟩ := a
    obtain ⟨g,G,s',h',eqn',ev'⟩ := b
    refine ⟨f*g,F*G,modular_binary (·*·) (fun h k ↦ h.mul k) s s', h.mul h',fun z ↦ congrArg₂ (·*·) (eqn z) (eqn' z),?_⟩
    filter_upwards [ev,ev',self_mem_nhdsWithin] with q h₁ h₂ nq
    simpa only [map_mul,Pi.mul_apply] using h₁.mul (show q ≠ 0 from nq) h₂
  | neg x hx a =>
    obtain ⟨f,F,s,h,eqn,ev⟩ := a
    refine ⟨-f,-F,modular_unary Neg.neg (fun h ↦ h.neg) s,h.neg,fun z ↦ congrArg Neg.neg (eqn z),?_⟩
    filter_upwards [ev] with q h₁
    have zero : Evaluates 0 q 0 := by simpa using eval_C 0 q
    simpa [map_neg] using zero.sub h₁
  | inv x hx a =>
    obtain ⟨f,F,s,h,eqn,ev⟩ := a
    exact ⟨f⁻¹,F⁻¹,modular_unary Inv.inv (fun h ↦ h.inv) s,h.inv,fun z ↦ congrArg Inv.inv (eqn z),
      by simpa only [map_inv₀] using eval_inv h ev⟩

theorem cusp_parameter_agree {w : ℕ} (hw : 0 < w) {Y Z : ℂ → ℂ}
    (e : ∀ z : ℍ, Y (Periodic.qParam w z) = Z (Periodic.qParam w z)) : Y =ᶠ[𝓝[≠] 0] Z := by
  have hr : 0 < (w:ℝ) := by exact_mod_cast hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq small
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one hr (mem_ball_zero_iff.mp small) (show q ≠ 0 from nq)
  simpa only [ofComplex_apply_of_im_pos pos, Periodic.qParam_right_inv hr.ne' (show q ≠ 0 from nq)] using
    e (ofComplex (Periodic.invQParam w q))

private theorem coeff_of_represents {w : ℕ} (hw : 0 < w) {f : ℍ → ℂ} {x : Laurent} (rep : Represents w f x)
    (n : ℤ) : IsAlgebraic ℚ ((classicalLaurent x).coeff n) := by
  obtain ⟨Y,_,v,e⟩ := rep.evaluates
  obtain ⟨Z,u,_,v',e',alg⟩ := rep.arithmetic_laurent
  have eqn := eval_unique e e' (cusp_parameter_agree hw fun z ↦ (v z).symm.trans (v' z))
  rw [eqn]; exact alg n

/-- At any fixed positive width all coefficients of every Laurent
fraction in the arithmetic field lie in the algebraic closure of ℚ. -/
theorem fieldAtWidth_arithmetic {w : ℕ} (hw : 0 < w) {x : Laurent} (hx : x ∈ fieldAtWidth w) :
    ∀ n : ℤ, IsAlgebraic ℚ ((classicalLaurent x).coeff n) := by
  let A := algebraicClosure ℚ ℂ
  let j := LaurentEquation.change A.val.toRingHom
  have sub : fieldAtWidth w ≤ j.fieldRange.comap classicalLaurent := by
    apply Subfield.closure_le.mpr
    rintro x ⟨f,_,rep⟩
    let s : LaurentSeries A := {
      coeff := fun n ↦ ⟨_, mem_algebraicClosure_iff.mpr (coeff_of_represents hw rep n)⟩
      isPWO_support' := (classicalLaurent x).isPWO_support.mono fun n h z ↦ h (Subtype.ext z) }
    exact ⟨s,by ext; rfl⟩
  obtain ⟨s,hs⟩ := sub hx
  intro n
  exact (congrArg (fun v : LaurentSeries ℂ ↦ v.coeff n) hs) ▸ mem_algebraicClosure_iff.mp (s.coeff n).property

/-- Identifies a specified Laurent fraction with the given meromorphic germ. -/
theorem represents_of_evaluation {w : ℕ} (hw : 0<w) {x : Laurent} (hx : x ∈ fieldAtWidth w)
    {f : ℍ → ℂ} {Y : ℂ → ℂ} (ym : MeromorphicAt Y 0)
    (yv : ∀ z : ℍ, f z = Y (Periodic.qParam w z))
    (ev : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates (classicalLaurent x) q (Y q)) : Represents w f x := by
  obtain ⟨v,rep⟩ := represents_of_arithmetic_laurent hw ⟨Y,ym,yv⟩ yv ev (fieldAtWidth_arithmetic hw hx)
  obtain ⟨Z,_,zv,ze⟩ := rep.evaluates
  have e := eval_unique ze ev (cusp_parameter_agree hw fun z ↦ (zv z).symm.trans (yv z))
  exact classicalLaurent.injective e ▸ rep

/-- Taking fractions in the definition of the arithmetic Fourier field
preserves the existence of a genuine representative of exactly that fraction. -/
theorem fieldAtWidth_represents {w : ℕ} (hw : 0 < w) {x : Laurent} (hx : x ∈ fieldAtWidth w) :
    ∃ f, IsCongruenceMeromorphicFunction f ∧ Represents w f x := by
  obtain ⟨f,Y,hf,ym,yv,ev⟩ := field_realized hx
  exact ⟨f,hf,represents_of_evaluation hw hx ym yv ev⟩

theorem TowerGenerator.value_surjective : Function.Surjective TowerGenerator.value := by
  intro x
  obtain ⟨w,v,hv,eqn⟩ := mem_tower.mp x.property
  obtain ⟨f,hf,rep⟩ := fieldAtWidth_represents w.property hv
  exact ⟨⟨w,f,hf,v,rep⟩,Subtype.ext eqn⟩

end OggCES.J0.CongruenceFourier

