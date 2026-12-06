import OggCES.GammaOneYangPhases
import OggCES.GammaOneDilationGroup
import Theorems.Thm_ModularCurve_SiegelUnit_prod_siegelFun_pow_specialLinearGroup_smul

/-! # Yang's transformation law for the unpowered generalized eta products -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J0 OggCES.J1 OggCES.J1.Dilation ModularCurve CongruenceSubgroup
open scoped MatrixGroups
open UpperHalfPlane

/-- The factor E_g of the manuscript, normalized to have leading coefficient one. -/
def factor (N : ℕ) (hn : 0 < N) (g : ℕ) (z : ℍ) : ℂ :=
  -siegelFun N g 0 (dilatePoint N hn z : ℂ)

/-- Yang's product with integral, possibly negative, exponents. -/
def product (N : ℕ) (hn : 0 < N) (m : ℕ → ℤ) (z : ℍ) : ℂ :=
  ∏ g ∈ indices N, (factor N hn g z)^(m g)

open P2MW.S_ModularCurve_SiegelUnit_prod_siegelFun_pow_specialLinearGroup_smul.SiegelTransport in
private theorem characteristic_shift (N : ℕ) [NeZero N] (g a A b : ℤ) (diag : a = 1+(N:ℤ)*A)
    (z : ℍ) :
    siegelFun N (g*a) (g*((N:ℤ)*b)) (z:ℂ) =
      phase N (a*b*g^2+(N:ℤ)*(A-b)*g) * siegelFun N g 0 (z:ℂ) := by
  have hR := siegelFun_add_int_mul_fst N g 0 z (g*A)
  rw [show g + g*A*(N:ℤ) = g*a by rw [diag]; ring] at hR
  have first : siegelFun N (g*a) 0 (z:ℂ) = (-1:ℂ)^(g*A) * siegelFun N g 0 (z:ℂ) := by
    simpa [dR] using hR
  have hS := siegelFun_add_int_mul_snd N (g*a) 0 (z:ℂ) (g*b)
  rw [show 0 + g*b*(N:ℤ) = g*((N:ℤ)*b) by ring, first, ← mul_assoc (dS N (g*a)^(g*b)) ((-1:ℂ)^(g*A)) _] at hS
  rw [hS]
  congr 1
  rw [dS,← Complex.exp_pi_mul_I,← Complex.exp_int_mul,← Complex.exp_int_mul,← Complex.exp_add]
  unfold phase
  congr 1
  push_cast
  field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast NeZero.ne N]
  ring

private theorem multiplier_product {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (μ : ℂ) (hμ : μ ≠ 0) : (∏ g ∈ s, μ^(m g)) = μ^(∑ g ∈ s, m g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hμ]

/-- For odd N, the two congruences on the exponents imply Γ₁(N)-invariance of
the actual product of Siegel functions, including at exponent primes two and three. -/
theorem product_gammaOne (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (lattice : YangLattice N m)
    (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma1 N) (z : ℍ) :
    product N (NeZero.pos N) m (γ • z) = product N (NeZero.pos N) m z := by
  let hn := NeZero.pos N
  have upper : γ ∈ Gamma0 (N*1) := by simpa only [Nat.mul_one] using Gamma1_in_Gamma0 N hγ
  obtain ⟨δ,⟨_,rel⟩,_⟩ := dilation_existsUnique hn γ upper
  obtain ⟨A,hA⟩ := (gammaOne_entries.mp hγ).1
  have diag : γ 0 0 = 1+(N:ℤ)*A := by omega
  have det : γ 0 0*γ 1 1-γ 0 1*γ 1 0=1 := (Matrix.det_fin_two γ.val).symm.trans γ.property
  obtain ⟨μ,hμ,law⟩ := siegelFun_specialLinearGroup_smul N δ
  let e (g : ℕ) : ℤ := γ 0 0*γ 0 1*(g:ℤ)^2+(N:ℤ)*(A-γ 0 1)*g
  have action (g : ℕ) : factor N hn g (γ • z) = μ * phase N (e g) * factor N hn g z := by
    unfold factor
    rw [CDT.Ihara.dilation_smul hn rel,law (g:ℤ) 0 (dilatePoint N hn z)]
    simp only [zero_mul,add_zero,rel.1,rel.2.1]
    rw [characteristic_shift N (g:ℤ) (γ 0 0) A (γ 0 1) diag]
    dsimp [e]
    ring
  have nz : μ ≠ 0 := fun h ↦ by simp [h] at hμ
  have wt : (∏ g ∈ indices N, μ^(m g)) = 1 := by
    rw [multiplier_product _ _ _ nz]
    have sum : (∑ g ∈ indices N, m g) = total N m := by simp [total,moment]
    obtain ⟨k,hk⟩ := lattice.1
    rw [sum,hk,zpow_mul,show μ^(12:ℤ)=1 from hμ,one_zpow]
  have shift : (∏ g ∈ indices N, phase N (e g)^(m g)) = 1 :=
    (prod_phase_zpow N _ e m).trans (phase_of_dvd hn (phase_index_divisible odd m lattice diag det))
  simp only [product,action,mul_zpow,Finset.prod_mul_distrib,wt,shift,one_mul]

end OggCES.J1.Yang

