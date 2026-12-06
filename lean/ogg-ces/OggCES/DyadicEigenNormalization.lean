import OggCES.DyadicHilbertDescent
import OggCES.DyadicProjectiveCharacters

/-! # Normalizing the complementary character of the square factor -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open groupCohomology
attribute [local instance] Units.mulDistribMulActionRight

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L]

theorem square_factor_character (B : Subgroup G) (i : Mu →* Lˣ) (inj : Function.Injective i)
    (sign : i muSign= -1) (fixed : ∀ (g : G) a, g • i a=i a) (x v k : Lˣ) (decomp : x=v*k^2)
    (θ : G →* Mu) (law : ∀ g, g • v=i (θ g)*v)
    (eigen : ∀ h : B, ∃ a : Mu, i a=h.val • x/x) :
    ∃ κ : B →* Mu, ∀ h, i (κ h)=h.val • k/k := by
  have existsRatio (h : B) : ∃ a : Mu, i a=h.val • k/k := by
    obtain ⟨a,ha⟩ := eigen h
    obtain ⟨b,hb⟩ := mu_has_roots (a/θ h.val) 2 (by decide)
    have sq : (h.val • k/k)^2=(i b)^2 := by
      calc
        _ = (h.val • x/x)/(h.val • v/v) := by
          rw [decomp,smul_mul',smul_pow',div_pow]
          apply Additive.ofMul.injective
          simp only [ofMul_mul,ofMul_div]
          abel
        _ = _ := by rw [← ha,law,mul_div_cancel_right,← map_pow,hb,map_div]
    rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp sq with plus|minus
    · exact ⟨b,plus.symm⟩
    · exact ⟨muSign*b,by rw [map_mul,sign,neg_one_mul,minus]⟩
  choose b hb using existsRatio
  refine ⟨{ toFun := b, map_one' := inj (by rw [hb,map_one,Subgroup.coe_one,one_smul,div_self']),
            map_mul' := ?_ },hb⟩
  intro g h
  apply inj
  have eh : h.val • k=i (b h)*k := eq_div_iff_mul_eq'.mp (hb h) |>.symm
  rw [map_mul,hb,Subgroup.coe_mul,mul_smul,eh,smul_mul',fixed,mul_div_assoc,← hb,mul_comm]

theorem normalized_eigen_factors {r e M m : ℕ} [hp : Fact r.Prime] (he : 0<e) (hm : 0 < m)
    {F : Type*} [Field F] [MulSemiringAction (projectiveProduct r e M m) F]
    [FaithfulSMul (projectiveProduct r e M m) F]
    (i : Mu →* Fˣ) (inj : Function.Injective i) (sign : i muSign= -1)
    (fixed : ∀ (q : projectiveProduct r e M m) a, q • i a=i a)
    (ψ : levelImage M m →* Mu) (atSign : ψ (imageSign M m)=muSign)
    (x v k : Fˣ) (decomp : x=v*k^2) (θ : projectiveProduct r e M m →* Mu)
    (law : ∀ q, q • v=i (θ q)*v)
    (eigen : ∀ h : borelProduct (r:=r) he M m, ∃ a : Mu, i a=h.val • x/x) :
    ∃ (v' k' : Fˣ) (θ' : projectiveProduct r e M m →* Mu) (κ' : borelProduct (r:=r) he M m →* Mu),
      x=v'*k'^2 ∧ (∀ q, q • v'=i (θ' q)*v') ∧ (∀ h, h.val • k'/k'=i (κ' h)) ∧
      (κ'.comp (imageInBorel he M m)=1 ∨ κ'.comp (imageInBorel he M m)=ψ) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (r^e) := ⟨(pow_pos hp.out.pos _).ne'⟩
  let B := borelProduct (r:=r) he M m
  obtain ⟨κ,hκ⟩ := square_factor_character B i inj sign fixed x v k decomp θ law eigen
  obtain ⟨lift,hl⟩ := normalize_complement he ψ atSign κ
  have coc : IsMulCocycle₁ (fun q ↦ i (lift q)) := by
    intro g h
    change i (lift (g*h))=g • i (lift h)*i (lift g)
    rw [map_mul,map_mul,fixed,mul_comm]
  obtain ⟨s,hs⟩ := hilbert90_of_faithful_action _ coc
  refine ⟨v*s^2,k/s,θ*lift^2,κ/(lift.comp B.subtype),?_,?_,?_,hl⟩
  · rw [decomp,div_pow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  · intro q
    have es : q • s=i (lift q)*s := div_eq_iff_eq_mul.mp (hs q)
    rw [smul_mul',smul_pow',law,es,mul_pow]
    change _=i (θ q*lift q^2)*(v*s^2)
    rw [map_mul,map_pow]
    ac_rfl
  · intro h
    change h.val • (k/s)/(k/s)=i (κ h/lift h.val)
    rw [smul_div',div_div_div_comm,← hκ,hs,map_div]

end OggCES.J0.DyadicCohomology

