module

public import OggCES.IntegerRootCDT
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-! Rational translates of both actual meromorphic factors of a radical.
The coefficient conjugates of a translated quotient are realized by
rational translations of its numerator. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open Matrix Matrix.GeneralLinearGroup
open Function Filter UpperHalfPlane ModularForm TraceCongruence CongruenceSubgroup ConjAct Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold NumberField Polynomial Topology Pointwise

/-- Translation by the rational displacement a/r on the upper half-plane. -/
def shiftBy (r a : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ := f (((a:ℝ)/r) +ᵥ z)

theorem shiftBy_succ (r a : ℕ) (f : ℍ → ℂ) :
    shiftBy r (a+1) f = RationalTranslation.translate r (shiftBy r a f) := by
  funext z
  change f (((↑(a+1):ℝ)/r)+ᵥ z) = f (((a:ℝ)/r)+ᵥ ((r:ℝ)⁻¹ +ᵥ z))
  rw [← add_vadd,Nat.cast_add,Nat.cast_one,add_div,one_div]

theorem shiftBy_allCusps {r : ℕ} (hr : 0 < r) (a : ℕ) {f : ℍ → ℂ}
    (hf : ComplexFourier.AtAllCusps f) : ComplexFourier.AtAllCusps (shiftBy r a f) := by
  induction a with
  | zero => rw [show shiftBy r 0 f = f by funext z; simp [shiftBy]]; exact hf
  | succ a ih => rw [shiftBy_succ]; exact ih.translate hr

/-- The shifted meromorphic function has a finite-index stabilizer even
when the original stabilizer is a noncongruence subgroup. -/
theorem shiftBy_finiteIndex (r a : ℕ) {H : Subgroup SL(2,ℤ)} (fi : H.FiniteIndex)
    {k : ℤ} {f : ℍ → ℂ} (inv : ∀ g ∈ H, f ∣[k] g = f) :
    ∃ J : Subgroup SL(2,ℤ), J.FiniteIndex ∧ ∀ g ∈ J, shiftBy r a f ∣[k] g = shiftBy r a f := by
  let q : ℚ := (a:ℚ)/r
  let T := upperRightHom (q:ℝ)
  let u := upperRightHom q
  have eqT : u.map (Rat.castHom ℝ) = T := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u,T]
  let J := conjGL H T
  have conj : ((toConjAct T⁻¹) • (H.map (mapGL ℝ))).IsArithmetic := by
    simpa only [map_inv,eqT] using Subgroup.IsArithmetic.conj (H.map (mapGL ℝ)) u⁻¹
  have shift : f ∣[k] T = shiftBy r a f := by
    rw [RationalTranslation.translation_slash]
    funext z
    simp [shiftBy,q]
  refine ⟨J,inferInstanceAs (((toConjAct T⁻¹ • H.map (mapGL ℝ)).comap (mapGL ℝ)).FiniteIndex),?_⟩
  intro g hg
  obtain ⟨v,hv,e⟩ := mem_conjGL.mp hg
  have comm : (v : GL (Fin 2) ℝ)*T = T*g := by rw [e]; group
  rw [← shift,SL_slash,← SlashAction.slash_mul,← comm,SlashAction.slash_mul,← SL_slash,inv v hv]

/-- One polynomial clears both signs of the divisor of the radical.
This supplies pointwise holomorphic factors before any rational translation. -/
theorem two_holomorphic_factors {N n : ℕ} (hn : 0 < N) (pos : 0 < n)
    (f : GlobalTate.field ℚ N hn.ne') (nf : f ≠ 0) (F : ℂ → ℂ)
    (mer : MeromorphicOn F {z | 0 < z.im})
    (repr : ∀ z : ℍ, ComplexFourier.rationalRealization hn z f = DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos))
    (R : CuspRoot n F) :
    ∃ A : ℤ[X], A ≠ 0 ∧ ∀ P : ℤ[X], P ≠ 0 → A ∣ P →
      let D := PoleClearing.clearingForm P ∘ ofComplex
      ∃ H J : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ AnalyticOnNhd ℂ J {z | 0 < z.im} ∧
        (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] D*R.root) ∧ (∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] D*R.root⁻¹) := by
  obtain ⟨A,na,bounds⟩ := ComplexFourier.complex_orders_bounded hn f nf F mer repr
  refine ⟨A,na,fun P np dv ↦ ?_⟩
  let D := PoleClearing.clearingForm P ∘ ofComplex
  have hd (z : ℍ) : MeromorphicAt D (z:ℂ) := ((UpperHalfPlane.mdifferentiable_iff.mp
    (PoleClearing.clearingForm P).holo').analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt
  have mr := R.normal.meromorphicOn
  obtain ⟨H,hH,eH⟩ := ComplexFourier.extension_of_order (Y := D*R.root)
    (fun z hz ↦ (hd ⟨z,hz⟩).mul (mr z hz)) (fun z ↦ by
      obtain ⟨d,e,cd,cf,lo,hi⟩ := bounds P np dv z
      exact ComplexFourier.root_order_bound pos (hd z) (mr _ z.im_pos) (R.power z) cd cf (by omega) lo)
  obtain ⟨J,hJ,eJ⟩ := ComplexFourier.extension_of_order (Y := D*R.root⁻¹)
    (fun z hz ↦ (hd ⟨z,hz⟩).mul (mr z hz).inv) (fun z ↦ by
      obtain ⟨d,e,cd,cf,lo,hi⟩ := bounds P np dv z
      have pw : (R.root⁻¹)^n =ᶠ[𝓝[≠] (z:ℂ)] F⁻¹ := by simpa only [inv_pow] using (R.power z).inv
      have of' : meromorphicOrderAt F⁻¹ (z:ℂ) = ((-e:ℤ):WithTop ℤ) := by
        rw [meromorphicOrderAt_inv,cf]; rfl
      exact ComplexFourier.root_order_bound pos (hd z) (mr _ z.im_pos).inv pw cd of' (by omega) (by omega))
  exact ⟨H,J,hH,hJ,eH,eJ⟩

private theorem shiftBy_modularForm {r : ℕ} (hr : 0 < r) {k : ℤ} (d : ModularForm 𝒮ℒ k) (a : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : ModularForm (Gamma m) k, (g : ℍ → ℂ) = shiftBy r a d := by
  induction a with
  | zero =>
    exact ⟨1,one_pos,RationalTranslation.fullFormAt d 1,funext (fun z ↦ by change d z = d ((↑(0:ℕ)/(r:ℝ)) +ᵥ z); simp)⟩
  | succ a ih =>
    obtain ⟨m,hm,g,hg⟩ := ih
    let _ : NeZero m := ⟨hm.ne'⟩
    refine ⟨m*r^2,Nat.mul_pos hm (pow_pos hr 2),RationalTranslation.translatedModularForm hm hr g
      (fun s hs ↦ g.slash_action_eq' _ ⟨s,hs,rfl⟩),?_⟩
    rw [shiftBy_succ,← hg]; rfl

/-- All analytic products obtained by shifting the first holomorphic factor
by a/r and leaving the reciprocal factor in place are weak modular forms.
Each has a genuine finite-index group and is meromorphic at every cusp. -/
theorem weak_shifted_products {n r : ℕ} (hr : 0 < r) {F : ℂ → ℂ} (R : CuspRoot n F)
    {k : ℤ} (d : ModularForm 𝒮ℒ k) {H J : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H {z | 0 < z.im}) (hJ : AnalyticOnNhd ℂ J {z | 0 < z.im})
    (eH : ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*R.root)
    (eJ : ∀ z : ℍ, J =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*R.root⁻¹)
    (a : ℕ) : ∃ (Γ : Subgroup SL(2,ℤ)) (periods : SL(2,ℤ) → ℕ), Γ.FiniteIndex ∧
      (∀ g, 0 < periods g) ∧
      shiftBy r a (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z) ∈ weakForms Γ (k+k) periods := by
  let f := fun z : ℍ ↦ R.root z
  have inv (g) (hg : g ∈ R.group) : f ∣[(0:ℤ)] g = f := by
    funext z
    simpa only [f,SL_slash_apply,neg_zero,zpow_zero,mul_one] using R.invariant g hg z
  obtain ⟨L,fi,shiftInv⟩ := shiftBy_finiteIndex r a R.finiteIndex inv
  let group := L ⊓ R.group
  let _ := R.finiteIndex
  have finite : group.FiniteIndex := inferInstanceAs (L ⊓ R.group).FiniteIndex
  let quotient := shiftBy r a f / f
  have qi (g) (hg : g ∈ group) : quotient ∣[(0:ℤ)] g = quotient := by
    funext z
    have h := congrFun (inv g hg.2) z
    have h' := congrFun (shiftInv g hg.1) z
    simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one] at h h' ⊢
    exact congrArg₂ (·/·) h' h
  have cf : ComplexFourier.AtAllCusps f := by
    intro g
    simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one] using R.cusps g
  have cq (g : SL(2,ℤ)) : ∃ w, 0 < w ∧ MeromorphicInParameter w (quotient ∣[(0:ℤ)] g) := by
    obtain ⟨v,hv,A,hA,aA⟩ := cf g
    obtain ⟨u,hu,B,hB,bB⟩ := shiftBy_allCusps hr a cf g
    have pos := Nat.mul_pos hu hv
    obtain ⟨C,hC,cC⟩ := (show MeromorphicInParameter v _ from ⟨A,hA,aA⟩).of_dvd pos (dvd_mul_left v u)
    obtain ⟨D,hD,dD⟩ := (show MeromorphicInParameter u _ from ⟨B,hB,bB⟩).of_dvd pos (dvd_mul_right u v)
    exact ⟨_,pos,D/C,hD.div hC,fun z ↦ by
      simpa only [quotient,SL_slash_apply,neg_zero,zpow_zero,mul_one,Pi.div_apply] using
        congrArg₂ (·/·) (dD z) (cC z)⟩
  obtain ⟨m,hm,g,hg⟩ := shiftBy_modularForm hr d a
  let _ : NeZero m := ⟨hm.ne'⟩
  let D := ModularForm.mul g (RationalTranslation.fullFormAt d m)
  obtain ⟨v,hv,wd⟩ := exists_weakForms_of_modularForm D
  let t := (a:ℝ)/r
  let product := shiftBy r a (fun z : ℍ ↦ H z) * (fun z : ℍ ↦ J z)
  have hprod (z : ℍ) : product ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (D ∘ ofComplex)*(quotient ∘ ofComplex) := by
    have zt : (((t +ᵥ z):ℍ):ℂ) = (z:ℂ)+t := by simp [coe_vadd,add_comm]
    have shift : Tendsto (fun q : ℂ ↦ q+t) (𝓝[≠] (z:ℂ)) (𝓝[≠] (z+t:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨((continuousAt_id.add_const (t:ℂ)).continuousWithinAt),?_⟩
      filter_upwards [self_mem_nhdsWithin] with q nq
      exact fun eqn ↦ nq (add_right_cancel eqn)
    have eh := eH (t +ᵥ z)
    rw [zt] at eh
    filter_upwards [shift.eventually eh,eJ z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with q plus minus hq
    let u : ℍ := ⟨q,hq⟩
    have co : (((t +ᵥ u):ℍ):ℂ) = q+t := by simp [u,coe_vadd,add_comm]
    change product (ofComplex q) = D (ofComplex q) * quotient (ofComplex q)
    rw [show ofComplex q = u from ofComplex_apply_of_im_pos hq]
    have qt : ofComplex (q+t) = t +ᵥ u := by rw [← co,ofComplex_apply]
    change H ((t+ᵥ u):ℍ) * J q = (g u*d u) * (f (t +ᵥ u)/f u)
    rw [co,plus,minus,congrFun hg u]
    simp only [Pi.mul_apply,Function.comp_apply,qt,ofComplex_apply_of_im_pos hq,Pi.inv_apply]
    change (d (t+ᵥ u)*R.root (q+t))*(d u*(R.root q)⁻¹) = _*((R.root ((t+ᵥ u):ℍ))/R.root q)
    rw [co,div_eq_mul_inv,show shiftBy r a (⇑d) u = d (t +ᵥ u) from rfl]
    ring
  have hol : MDiff product := by
    have first (z : ℍ) : MDiffAt (fun u : ℍ ↦ H ((u:ℂ)+t)) z := by
      have pos : 0 < ((z:ℂ)+(t:ℂ)).im := by simpa [Complex.add_im] using z.im_pos
      exact (hH _ pos).differentiableAt.mdifferentiableAt.comp z ((mdifferentiable_coe z).add mdifferentiableAt_const)
    have second : MDiff (fun z : ℍ ↦ J z) := fun z ↦
      (hJ z z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z)
    have fst : MDiff (shiftBy r a (fun z : ℍ ↦ H z)) := by
      have eq : shiftBy r a (fun z : ℍ ↦ H z) = fun u : ℍ ↦ H ((u:ℂ)+t) := by
        funext z; simp [shiftBy,t,coe_vadd,add_comm]
      rw [eq]; exact first
    exact fst.mul second
  obtain ⟨fi',w,hw,wf⟩ := weakForms_of_cleared_germs finite hm qi
    (fun s hs ↦ D.slash_action_eq' _ ⟨s,hs,rfl⟩) cq (fun s ↦ ⟨v s,hv s,wd.2.2 s⟩) hol hprod
  exact ⟨_,w,fi',hw,wf⟩

end OggCES.J0.PadicDisc
