module

public import OggCES.RationalCuspGerm
public import OggCES.RationalTranslation

/-! Congruence and meromorphicity at every cusp for plane fractions and
their actual translates. The rational change of parameter at a cusp is
computed from an integral triangular decomposition. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ComplexFourier

open Function Filter UpperHalfPlane Polynomial TraceCongruence CongruenceSubgroup ModularForm
open scoped Topology MatrixGroups Polynomial Manifold

def AtAllCusps (f : ℍ → ℂ) : Prop :=
  ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (fun z ↦ f (g • z))

theorem AtAllCusps.transform {f : ℍ → ℂ} (hf : AtAllCusps f) (γ : SL(2,ℤ)) :
    AtAllCusps (fun z ↦ f (γ • z)) := by
  intro g
  simpa only [mul_smul] using hf (γ*g)

theorem AtAllCusps.dilate {f : ℍ → ℂ} (hf : AtAllCusps f) {d : ℕ} (hd : 0 < d) :
    AtAllCusps (f ∘ dilatePoint d hd) := by
  intro g
  obtain ⟨s⟩ := split_nonempty d hd g
  obtain ⟨w,hw,A,hm,rep⟩ := hf s.h
  let c := Periodic.qParam w ((s.t:ℂ)/s.k)
  have transform (z : ℍ) : Periodic.qParam w (s.arg z) = c*(Periodic.qParam (w*s.k:ℕ) z)^s.a := by
    simp only [c,Periodic.qParam,← Complex.exp_natCast_mul,← Complex.exp_add,CuspSplit.arg,
      Complex.ofReal_natCast,Nat.cast_mul,Complex.ofReal_mul]
    congr 1
    have hk : (s.k:ℂ) ≠ 0 := by exact_mod_cast s.kpos.ne'
    have nw : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp
    ring
  have atZero : MeromorphicAt A (c*(0:ℂ)^s.a) := by simpa [s.apos.ne'] using hm
  refine ⟨w*s.k,Nat.mul_pos hw s.kpos,fun q ↦ A (c*q^s.a),
    atZero.comp_analyticAt (g := fun q : ℂ ↦ c*q^s.a) (by fun_prop),fun z ↦ ?_⟩
  change f (dilatePoint d hd (g • z)) = _
  rw [show dilatePoint d hd (g • z) = s.h • s.arg z from UpperHalfPlane.ext (s.mobius z).1.symm]
  exact (rep (s.arg z)).trans (congrArg A (transform z))

theorem AtAllCusps.translate {f : ℍ → ℂ} (hf : AtAllCusps f) {r : ℕ} (hr : 0 < r) :
    AtAllCusps (RationalTranslation.translate r f) := by
  have h := (((((hf.transform ModularGroup.S).dilate hr).transform ModularGroup.S).transform ModularGroup.T).dilate hr)
  convert h using 1
  funext z
  change f ((r:ℝ)⁻¹ +ᵥ z) = f (ModularGroup.S • dilatePoint r hr
    (ModularGroup.S • (ModularGroup.T • dilatePoint r hr z)))
  apply congrArg f
  apply UpperHalfPlane.ext
  simp only [modular_T_smul,modular_S_smul,coe_vadd,dilatePoint,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_one]
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [inv_neg,mul_neg,neg_neg,mul_inv_rev,inv_inv]
  field_simp

private theorem cusp_div {f h : ℍ → ℂ} (hf : AtAllCusps f) (hh : AtAllCusps h) : AtAllCusps (f/h) := by
  intro g
  obtain ⟨u,hu,fu⟩ := hf g
  obtain ⟨v,hv,hv'⟩ := hh g
  have pos := Nat.mul_pos hu hv
  obtain ⟨F,hF,vF⟩ := fu.of_dvd pos (dvd_mul_right u v)
  obtain ⟨H,hH,vH⟩ := hv'.of_dvd pos (dvd_mul_left v u)
  exact ⟨u*v,pos,F/H,hF.div hH,fun z ↦ congrArg₂ (·/·) (vF z) (vH z)⟩

private theorem j_at_cusps : AtAllCusps analyticJ := by
  intro g
  let A := fun q : ℂ ↦ analyticJUnit q / q
  refine ⟨1,one_pos,A,analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt,fun z ↦ ?_⟩
  change analyticJ (g • z) = _
  rw [analyticJ_invariant,analyticJ_eq_unit_div_q]
  simp [A]

theorem bivar_mer (P : ℂ[X][X]) {X Y : ℂ → ℂ} (hx : MeromorphicAt X 0)
    (hy : MeromorphicAt Y 0) : MeromorphicAt (fun z ↦ (P.map (evalRingHom (X z))).eval (Y z)) 0 := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simpa only [Polynomial.map_add,eval_add] using! ha.add hb
  | monomial i c =>
    simpa only [Polynomial.map_monomial,Polynomial.coe_evalRingHom,eval_monomial]
      using! (polynomial_eval_meromorphicAt_zero c hx).mul (hy.pow i)

theorem plane_at_cusps {N : ℕ} (hn : 0 < N) (P : ℂ[X][X]) : AtAllCusps (evaluateOnGammaZero hn P) := by
  intro g
  obtain ⟨u,hu,fu⟩ := j_at_cusps g
  obtain ⟨v,hv,fv⟩ := j_at_cusps.dilate hn g
  have pos := Nat.mul_pos hu hv
  obtain ⟨U,hU,uval⟩ := fu.of_dvd pos (dvd_mul_right u v)
  obtain ⟨V,hV,vval⟩ := fv.of_dvd pos (dvd_mul_left v u)
  refine ⟨u*v,pos,_,bivar_mer P hU hV,fun z ↦ ?_⟩
  change (P.map (evalRingHom (analyticJ (g • z)))).eval (analyticJ (dilatePoint N hn (g • z))) = _
  change ∀ z : ℍ, analyticJ (dilatePoint N hn (g • z)) = V _ at vval
  change ∀ z : ℍ, analyticJ (g • z) = U _ at uval
  rw [uval,vval]

/-- The two radicands used in the descent have actual meromorphic cusp
parameters at all cusps, including after translation by 1/r. -/
theorem plane_radicands_modular {N r : ℕ} (hn : 0 < N) (hr : 0 < r) (A B : ℂ[X][X]) :
    let f := evaluateOnGammaZero hn A / evaluateOnGammaZero hn B
    IsCongruenceMeromorphicFunction f ∧ IsCongruenceMeromorphicFunction (RationalTranslation.translate r f / f) := by
  let f := evaluateOnGammaZero hn A / evaluateOnGammaZero hn B
  have fi (g : SL(2,ℤ)) (hg : g ∈ Gamma N) : f ∣[(0:ℤ)] g = f := by
    have mem : g ∈ Gamma0 N := Gamma0_mem.mpr (Gamma_mem.mp hg).2.2.1
    funext z
    simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one]
    simp only [f,Pi.div_apply,evaluateOnGammaZero,analyticJ_invariant,analyticJ_dilate_invariant hn mem]
  have fm (z : ℍ) : MeromorphicAt (f ∘ ofComplex) (z:ℂ) := by
    have h (P : ℂ[X][X]) := ((UpperHalfPlane.mdifferentiable_iff.mp (evaluateOnGammaZero_holomorphic hn P)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt
    exact (h A).div (h B)
  have cusps := cusp_div (plane_at_cusps hn A) (plane_at_cusps hn B)
  have lift {F : ℍ → ℂ} (h : AtAllCusps F) (g : SL(2,ℤ)) :
      ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (F ∣[(0:ℤ)] g) := by
    simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one] using h g
  refine ⟨⟨⟨N,hn,fi⟩,fm,lift cusps⟩,⟨⟨N*r^2,Nat.mul_pos hn (pow_pos hr 2),RationalTranslation.translate_ratio_invariant hr fi⟩,?_,lift (cusp_div (cusps.translate hr) cusps)⟩⟩
  intro z
  let t := (r:ℝ)⁻¹
  have shifted : MeromorphicAt (fun v : ℂ ↦ (f ∘ ofComplex) (v+t)) (z:ℂ) :=
    (show MeromorphicAt (f ∘ ofComplex) ((z:ℂ)+t) by simpa only [coe_vadd,add_comm] using fm (t +ᵥ z)).comp_analyticAt
      (g := fun v : ℂ ↦ v+t) (analyticAt_id.add analyticAt_const)
  apply (MeromorphicAt.meromorphicAt_congr (g := (fun v : ℂ ↦ (f ∘ ofComplex) (v+t))/(f ∘ ofComplex)) ?_).mpr (shifted.div (fm z))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with v hv
  have ht : 0 < (v+(t:ℂ)).im := by simpa using hv
  change f (t +ᵥ ofComplex v) / f (ofComplex v) = f (ofComplex (v+t)) / f (ofComplex v)
  rw [show t +ᵥ ofComplex v = ofComplex (v+t) by
    apply UpperHalfPlane.ext
    simp [coe_vadd,ofComplex_apply_of_im_pos hv,ofComplex_apply_of_im_pos ht,add_comm]]

end OggCES.J0.ComplexFourier
