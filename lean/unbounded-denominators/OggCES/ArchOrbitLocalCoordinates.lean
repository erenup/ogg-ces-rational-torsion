module

public import OggCES.ArchSingularConjugates
public import OggCES.JRamification
public import OggCES.WeakOrbitPolynomial
public import OggCES.HeckeGermBranches
public import OggCES.ComplexPlanePoints
public import OggCES.MeromorphicRoots
public import OggCES.BoundedGermCDT
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The actual local coordinates and Taylor factorizations for the full orbit
of a finite-index weak modular function on the complex upper half-plane. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.ArchConvergence
open UpperHalfPlane ModularForm Filter Function Polynomial TraceCongruence WeakOrbit
open scoped MatrixGroups Manifold Topology

/-- A local analytic map of finite positive order takes the form β+t^e
in an analytic coordinate on the source. Both changes of coordinate are
constructed at the actual base point. -/
theorem ramified_coordinates {J : ℂ → ℂ} (b : ℂ) (hol : AnalyticAt ℂ J b)
    (finite : analyticOrderAt (fun w ↦ J w-J b) b ≠ ⊤) :
    let e := analyticOrderNatAt (fun w ↦ J w-J b) b
    ∃ τ p : ℂ → ℂ, AnalyticAt ℂ τ b ∧ τ b = 0 ∧ AnalyticAt ℂ p 0 ∧ p 0 = b ∧
      (∀ᶠ w in 𝓝 b, J w = J b + (τ w)^e) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), J (p t) = J b + t^e) := by
  let e := analyticOrderNatAt (fun w ↦ J w-J b) b
  have a : AnalyticAt ℂ (fun w ↦ J w-J b) b := hol.sub analyticAt_const
  have pos : 0 < e := Nat.pos_of_ne_zero <| by
    intro zero
    have h := Nat.cast_analyticOrderNatAt finite
    change (e:ℕ∞) = _ at h
    rw [zero,Nat.cast_zero] at h
    exact (a.analyticOrderAt_eq_zero.mp h.symm) (sub_self _)
  obtain ⟨g,ag,ng,eqn⟩ := a.analyticOrderAt_ne_top.mp finite
  obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp (ag.eventually_analyticAt.and (ag.continuousAt.eventually_ne ng))
  let U := Metric.ball b r
  let _ : ContractibleSpace U := (convex_ball b r).contractibleSpace ⟨b,Metric.mem_ball_self hr⟩
  have sc : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨R,hR,pow⟩ := exists_analytic_root_on sc Metric.isOpen_ball (fun _ h ↦ (good h).1) (fun _ h ↦ (good h).2) pos
  have ar := hR b (Metric.mem_ball_self hr)
  let τ := fun w : ℂ ↦ (w-b)*R w
  have aτ : AnalyticAt ℂ τ b := (analyticAt_id.sub analyticAt_const).mul ar
  have center : τ b = 0 := by simp [τ]
  have dτ : deriv τ b ≠ 0 := by
    have d := (((hasDerivAt_id b).sub_const b).mul ar.differentiableAt.hasDerivAt).deriv
    have ne : R b ≠ 0 := fun e0 ↦ ng ((pow b).symm.trans (by rw [e0,zero_pow pos.ne']))
    have eq : deriv τ b = R b := by simpa [τ,Pi.mul_def] using d
    exact eq ▸ ne
  let p := aτ.hasStrictDerivAt.localInverse τ (deriv τ b) b dτ
  have ap : AnalyticAt ℂ p 0 := center ▸ aτ.analyticAt_localInverse dτ
  have right : ∀ᶠ t in 𝓝 (0:ℂ), τ (p t) = t := center ▸ aτ.hasStrictDerivAt.eventually_right_inverse dτ
  have pc : p 0 = b := by simpa only [center] using (aτ.hasStrictDerivAt.eventually_left_inverse dτ).self_of_nhds
  have fwd : ∀ᶠ w in 𝓝 b, J w = J b + (τ w)^e := by
    filter_upwards [eqn] with w hw
    change J w - J b = (w-b)^e * g w at hw
    simp only [τ,mul_pow,pow]
    linear_combination hw
  have tp : Tendsto p (𝓝 0) (𝓝 b) := pc ▸ ap.continuousAt
  exact ⟨τ,p,aτ,center,ap,pc,fwd,by filter_upwards [tp.eventually fwd,right] with t h r; rwa [r] at h⟩

/-- The order in the actual upper-half-plane coordinate, prior to dividing
by the elliptic stabilizer. -/
def jMultiplicity (z : ℍ) : ℕ :=
  analyticOrderNatAt (fun w : ℂ ↦ analyticJ (ofComplex w)-analyticJ z) (z:ℂ)

private theorem in_chart {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

theorem j_coordinates (z : ℍ) :
    ∃ τ p : ℂ → ℂ, AnalyticAt ℂ τ (z:ℂ) ∧ τ z = 0 ∧ AnalyticAt ℂ p 0 ∧ p 0 = z ∧
      (∀ᶠ w in 𝓝 (z:ℂ), analyticJ (ofComplex w) = analyticJ z + (τ w)^(jMultiplicity z)) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), analyticJ (ofComplex (p t)) = analyticJ z + t^(jMultiplicity z)) := by
  let J := analyticJ ∘ ofComplex
  have finite : analyticOrderAt (fun w ↦ J w-J (z:ℂ)) (z:ℂ) ≠ ⊤ := by
    intro top
    have he := analyticOrderAt_eq_top.mp top
    have eqn : (analyticJ ∘ ofComplex) =ᶠ[𝓝[≠] (z:ℂ)] ((fun _ : ℍ ↦ analyticJ z) ∘ ofComplex) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds he] with t ht
      simpa [J,sub_eq_zero] using ht
    have same := HeckeBranches.analytic_unique z analyticJ_holomorphic mdifferentiable_const eqn
    obtain ⟨x,hx⟩ := analyticJ_surjective (analyticJ z + 1)
    have impossible := congrFun same x
    simp [hx] at impossible
  simpa only [J,comp_apply,ofComplex_apply,jMultiplicity] using ramified_coordinates (J:=J) (z:ℂ) (in_chart analyticJ_holomorphic z) finite

private def analyticRing : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun ha hb ↦ ha.add hb
  mul_mem' := fun ha hb ↦ ha.mul hb
  neg_mem' := fun ha ↦ ha.neg

private def tay : analyticRing →+* Series where
  toFun u := taylorAtZero u.val
  map_zero' := by simpa [Pi.zero_def] using PadicDisc.taylor_const 0
  map_one' := taylorAtZero_one
  map_mul' u v := taylorAtZero_mul u.property v.property
  map_add' u v := by
    ext n
    simp only [Subring.coe_add,taylorAtZero,PowerSeries.coeff_mk,map_add,
      iteratedDeriv_add u.property.contDiffAt v.property.contDiffAt,mul_add]

private def ac : ℂ →+* analyticRing := (Pi.constRingHom ℂ ℂ).codRestrict _ fun _ ↦ analyticAt_const

private def av : analyticRing := ⟨id,analyticAt_id⟩

private def apoly : ℂ[X] →+* analyticRing := eval₂RingHom ac av

private def aparam (A : ℂ[X]) : ℂ[X] →+* analyticRing := eval₂RingHom ac (apoly A)

private def evalA (t : ℂ) : analyticRing →+* ℂ := (Pi.evalRingHom _ t).comp analyticRing.subtype

private theorem tay_poly : tay.comp apoly = Polynomial.coeToPowerSeries.ringHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [apoly]; exact PadicDisc.taylor_const a
  · simp [apoly]; exact PadicDisc.taylor_id

private theorem tay_param (A : ℂ[X]) : tay.comp (aparam A) = parameter A := by
  apply Polynomial.ringHom_ext
  · intro a; simp [aparam,parameter]; exact PadicDisc.taylor_const a
  · simpa [aparam,parameter] using DFunLike.congr_fun tay_poly A

private theorem val_apoly (t : ℂ) : (evalA t).comp apoly = evalRingHom t := by
  apply Polynomial.ringHom_ext <;> simp [apoly,evalA,ac,av]

private theorem val_aparam (A : ℂ[X]) (t : ℂ) : (evalA t).comp (aparam A) = evalRingHom (A.eval t) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [aparam,evalA,ac]
  · simpa [aparam] using DFunLike.congr_fun (val_apoly t) A

/-- A finite factorization by genuine analytic functions near the origin yields
a simultaneous factorization by their individual Taylor series. -/
theorem taylor_local_factorization {I : Type*} [Fintype I] (P : ℂ[X][X])
    (A : ℂ[X]) (b : I → ℂ → ℂ) (hb : ∀ i, AnalyticAt ℂ (b i) 0)
    (fac : ∀ᶠ t in 𝓝 (0:ℂ), P.map (evalRingHom (A.eval t)) = ∏ i, (X-C (b i t))) :
    P.map (parameter A) = ∏ i, (X-C (taylorAtZero (b i))) := by
  classical
  let v (i : I) : analyticRing := ⟨b i,hb i⟩
  let Q := P.map (aparam A)
  let G := ∏ i, (X-C (v i))
  have atT : ∀ᶠ t in 𝓝 (0:ℂ), Q.map (evalA t) = G.map (evalA t) := by
    filter_upwards [fac] with t ht
    simp only [Q,G,Polynomial.map_map,val_aparam,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact ht
  have eq : Q.map tay = G.map tay := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    simp only [Polynomial.coeff_map]
    apply taylorAtZero_congr
    filter_upwards [atT] with t ht
    have := congrArg (fun S : ℂ[X] ↦ S.coeff n) ht
    simp only [Polynomial.coeff_map] at this
    exact this
  simp only [Q,G,Polynomial.map_map,tay_param,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at eq
  exact eq

/-- For the actual full orbit equation of a finite-index modular function,
every upper-half-plane point supplies the whole formal factorization in
the ramified j-coordinate. -/
theorem orbit_local_coordinates {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) :
    letI := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
    ∃ P : ℂ[X][X], P.Monic ∧ (∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
        ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))) ∧ ∀ z : ℍ,
      ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧ p 0 = z ∧
        P.map (parameter (C (analyticJ z)+X^(jMultiplicity z))) =
          ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (taylorAtZero (fun t ↦ branch Γ f i (ofComplex (p t))))) := by
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  obtain ⟨P,mon,orbit⟩ := analytic_orbit_equation hw hf
  refine ⟨P,mon,orbit,fun z ↦ ?_⟩
  obtain ⟨_,p,_,_,ap,pc,_,eqn⟩ := j_coordinates z
  refine ⟨p,ap,pc,taylor_local_factorization P _ _ (fun i ↦ ?_) ?_⟩
  · have e : branch Γ f i = f ∣[(0:ℤ)] i.out⁻¹ := by ext x; simp [branch,SL_slash_apply]
    have ho : MDiff (branch Γ f i) := by rw [e]; exact hf.1.slash 0 _
    have h := in_chart ho z
    exact ((pc.symm ▸ h) : AnalyticAt ℂ (branch Γ f i ∘ ofComplex) (p 0)).comp ap
  · filter_upwards [eqn] with t ht
    simpa only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,ht] using orbit (ofComplex (p t))

/-- At every actual point the conjugated orbit equation factors by analytic
branches on the upper half-plane, including all elliptic and crossing values. -/
theorem conjugate_orbit_charts {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) :
    letI := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
    ∃ P : ℂ[X][X], P.Monic ∧ (∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
        ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))) ∧ ∀ (σ : ℂ ≃+* ℂ) (z : ℍ),
      ∃ B : (SL(2,ℤ) ⧸ Γ) → ℂ → ℂ, (∀ i, AnalyticAt ℂ (B i) (z:ℂ)) ∧
        ∀ᶠ w in 𝓝 (z:ℂ), (P.map (mapRingHom σ.toRingHom)).map (evalRingHom (analyticJ (ofComplex w))) =
          ∏ i, (X-C (B i w)) := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  obtain ⟨P,mon,orbit,charts⟩ := orbit_local_coordinates hw hf
  refine ⟨P,mon,orbit,fun σ z ↦ ?_⟩
  obtain ⟨x,hx⟩ := analyticJ_surjective (σ.symm (analyticJ z))
  have ex : σ (analyticJ x) = analyticJ z := by simp [hx]
  have mult : jMultiplicity x = jMultiplicity z := by
    simp only [jMultiplicity,analyticJ_local_multiplicity]
    have eq0 : analyticJ x = 0 ↔ analyticJ z = 0 := by rw [← ex]; simp
    have eq1728 : analyticJ x = 1728 ↔ analyticJ z = 1728 := by
      calc analyticJ x = 1728 ↔ σ (analyticJ x) = σ 1728 := σ.injective.eq_iff.symm
           _ ↔ _ := by rw [ex,map_ofNat]
    simp only [eq0,eq1728]
  obtain ⟨p,_,_,split⟩ := charts x
  obtain ⟨r,hr,analytic,roots⟩ := conjugate_local_splitting σ.toRingHom P _ _ split
  obtain ⟨τ,_,aτ,tc,_,_,jτ,_⟩ := j_coordinates z
  let F (i : SL(2,ℤ) ⧸ Γ) := diskSum (PowerSeries.map σ.toRingHom
    (taylorAtZero (fun t ↦ branch Γ f i (ofComplex (p t)))))
  refine ⟨fun i ↦ F i ∘ τ,fun i ↦ (analytic i (τ z) (tc ▸ Metric.mem_ball_self hr)).comp aτ,?_⟩
  have tz : Tendsto τ (𝓝 (z:ℂ)) (𝓝 (0:ℂ)) := tc ▸ aτ.continuousAt
  filter_upwards [tz.eventually (Metric.ball_mem_nhds (0:ℂ) hr),jτ] with w small j
  have fac := roots (τ w) small
  simp only [Polynomial.map_add,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,ex,mult,← j] at fac
  exact fac

end OggCES.J0.ArchConvergence
