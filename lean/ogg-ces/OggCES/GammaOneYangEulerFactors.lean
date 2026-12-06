import OggCES.GammaOneYangLeadingTerm
import OggCES.EulerRoot
import Theorems.Thm_ModularCurve_SiegelUnit_exists_isIntegral_hasSum_siegelFun
import Theorems.Thm_ModularCurve_SiegelUnit_differentiableOn_siegelFun

/-! # Integral Euler factors and analytic values of the generalized eta functions -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J0 OggCES.J1 UpperHalfPlane Function Polynomial
open P2MW.S_ModularCurve_SiegelUnit_exists_isIntegral_hasSum_siegelFun.ModularCurve.SiegelUnit.SEXP1
open scoped PowerSeries.WithPiTopology Manifold

/-- The exponent at q^(k+1) from the two residue classes of g. -/
def residueExponent (N g k : ℕ) : ℤ :=
  (if ((k+1:ℕ):ZMod N) = (g:ZMod N) then 1 else 0) +
    (if ((k+1:ℕ):ZMod N) = -(g:ZMod N) then 1 else 0)

private def eulerPolynomial (N g k : ℕ) : ℤ[X] :=
  (if ((k+1:ℕ):ZMod N) = (g:ZMod N) then 1-X else 1) *
    (if ((k+1:ℕ):ZMod N) = -(g:ZMod N) then 1-X else 1)

private theorem polynomial_constant (N g k : ℕ) : (eulerPolynomial N g k).coeff 0 = 1 := by
  unfold eulerPolynomial
  split_ifs <;> simp [Polynomial.mul_coeff_zero]

private theorem polynomial_map (N g k : ℕ) :
    (eulerPolynomial N g k).map (Int.castRingHom ℂ) = Pc N g 1 1 k := by
  unfold eulerPolynomial Pc
  split_ifs <;> simp

private theorem formal_factor (N g k : ℕ) :
    EulerProdFam.fac (eulerPolynomial N g) k = EulerRoot.factor k (residueExponent N g k) := by
  unfold EulerProdFam.fac eulerPolynomial residueExponent
  rw [EulerRoot.factor_add,map_mul,Polynomial.coe_mul]
  have one : EulerRoot.factor (R:=ℤ) k 1 = 1-PowerSeries.X^(k+1) := by
    simpa using EulerRoot.factor_nat (R:=ℤ) k 1
  split_ifs <;> simp [one,Polynomial.expand_X]

/-- The power series of the two residue classes has integer Euler coordinates. -/
theorem factor_formal_euler (N g : ℕ) :
    EulerProdFam.W (Pc N g 1 1) =
      PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product (residueExponent N g)) := by
  have wi : EulerProdFam.W (eulerPolynomial N g) = EulerRoot.product (residueExponent N g) := by
    exact ((EulerRoot.hasProd_factor _).congr_fun fun k ↦ formal_factor N g k).tprod_eq
  rw [← wi,EulerProdFam.map_W (Int.castRingHom ℂ) continuous_of_discreteTopology (polynomial_constant N g)]
  exact congrArg EulerProdFam.W (funext fun k ↦ (polynomial_map N g k).symm)

/-- The Euler product after division by the leading exponential. -/
def factorUnit (N g : ℕ) (q : ℂ) : ℂ := ∏' k : ℕ, (Pc N g 1 1 k).eval (q^(k+1))

/-- This is an equality of convergent power series on the complex unit disk. -/
theorem factorUnit_hasSum (N g : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (((EulerRoot.product (residueExponent N g)).coeff k : ℤ):ℂ)*q^k)
      (factorUnit N g q) := by
  have h := EulerProdFam.hasSum_coeff_W (Pc_coeff_zero N g 1 1) M2_coeff_zero
    (Pc_dom N g (u:=1) (v:=1) (by simp) (by simp)) hq
  simpa only [factorUnit,factor_formal_euler,PowerSeries.coeff_map,Int.coe_castRingHom] using h

theorem factorUnit_ne_zero (N g : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : factorUnit N g q ≠ 0 := by
  apply EulerProdFam.tprod_eval_ne_zero (Pc_coeff_zero N g 1 1)
    (Pc_dom N g (u:=1) (v:=1) (by simp) (by simp)) hq
  intro k
  have hn : q^(k+1) ≠ 1 := by
    intro eqn
    have small := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    rw [← norm_pow,eqn,norm_one] at small
    exact (lt_irrefl _ small)
  rw [Pc_eval]
  split_ifs <;> simp [sub_ne_zero.mpr hn.symm]

private theorem qParam_dilation {N : ℕ} (hn : 0 < N) (z : ℍ) :
    ArchSkel.qN N (dilatePoint N hn z) = Periodic.qParam 1 (z:ℂ) := by
  unfold ArchSkel.qN Periodic.qParam
  congr 1
  change 2*Real.pi*Complex.I*((N:ℂ)*(z:ℂ))/(N:ℂ) = _
  push_cast
  field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne']

/-- The value of the actual Siegel function at Nz, including the Bernoulli prefactor. -/
theorem factor_eq_leading_mul_unit {N g : ℕ} (hn : 0 < N) (hg : 0 < g) (hgN : g < N) (z : ℍ) :
    factor N hn g z = leadingTerm N g z * factorUnit N g (Periodic.qParam 1 z) := by
  let t := dilatePoint N hn z
  have powEq : Complex.exp
      (2*Real.pi*Complex.I*(6*(g:ℂ)^2-6*(g:ℂ)*(N:ℂ)+(N:ℂ)^2)*(t:ℂ)/(12*(N:ℂ)^2)) =
        leadingTerm N g z := by
    unfold leadingTerm bernoulliNumerator
    congr 1
    change _*((N:ℂ)*(z:ℂ))/(12*(N:ℂ)^2) = _
    push_cast
    field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne']
  have eqn := hasSum_coef N hn g hgN 0 t
  have qp : ArchSkel.qN N t = Periodic.qParam 1 z := qParam_dilation hn z
  simp only [coef,if_neg hg.ne',zeta,Int.cast_zero,mul_zero,zero_div,Complex.exp_zero,inv_one,one_mul,
    Int.cast_natCast,zero_mul,powEq,neg_mul,div_neg,qp,factor_formal_euler,PowerSeries.coeff_map,
    Int.coe_castRingHom] at eqn
  have comp := eqn.unique (factorUnit_hasSum N g (Periodic.norm_qParam_lt_one zero_lt_one z.im_pos))
  have nz : leadingTerm N g z ≠ 0 := Complex.exp_ne_zero _
  rw [← neg_div] at comp
  exact ((div_eq_iff nz).mp comp).trans (mul_comm _ _)

theorem factor_ne_zero {N g : ℕ} (hn : 0 < N) (hg : 0 < g) (hgN : g < N) (z : ℍ) :
    factor N hn g z ≠ 0 := by
  rw [factor_eq_leading_mul_unit hn hg hgN]
  exact mul_ne_zero (Complex.exp_ne_zero _) (factorUnit_ne_zero _ _ (Periodic.norm_qParam_lt_one zero_lt_one z.im_pos))

/-- Each signed product is nowhere zero in the upper half plane. -/
theorem product_ne_zero (N : ℕ) (hn : 0 < N) (m : ℕ → ℤ) (z : ℍ) : product N hn m z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro g h
  have hg := Finset.mem_Icc.mp (show g ∈ Finset.Icc 1 ((N-1)/2) from h)
  exact zpow_ne_zero _ (factor_ne_zero hn (by omega) (by omega) z)

/-- The signed product is holomorphic on the upper half-plane, including at elliptic points. -/
theorem product_differentiableOn (N : ℕ) (hn : 0 < N) (m : ℕ → ℤ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ product N hn m (ofComplex w)) {w : ℂ | 0 < w.im} := by
  apply DifferentiableOn.fun_finsetProd
  intro g hg
  have limits := Finset.mem_Icc.mp (show g ∈ Finset.Icc 1 ((N-1)/2) from hg)
  have single : DifferentiableOn ℂ (fun w : ℂ ↦ factor N hn g (ofComplex w)) {w : ℂ | 0 < w.im} := by
    have mulN : Differentiable ℂ (fun w : ℂ ↦ (N:ℂ)*w) := by fun_prop
    have inside : Set.MapsTo (fun w : ℂ ↦ (N:ℂ)*w) {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := by
      intro w hw
      change 0 < ((N:ℂ)*w).im
      exact (dilatePoint N hn (⟨w,hw⟩:ℍ)).im_pos
    have comp := (ModularCurve.SiegelUnit.differentiableOn_siegelFun N g 0).1.comp mulN.differentiableOn inside
    apply comp.neg.congr
    intro w hw
    simp only [factor,ofComplex_apply_of_im_pos hw]
    rfl
  exact single.zpow (.inl fun w _ ↦ factor_ne_zero hn (by omega) (by omega) (ofComplex w))

end OggCES.J1.Yang
