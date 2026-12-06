import OggCES.GammaOneYangRationalFunctions
import OggCES.GammaOneDiamondOrders
import OggCES.GammaOneGeometricCusps
import OggCES.CubicEtaCuspOrder

/-! # Orders of single powered Yang units at diamond translates of infinity -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J0 ModularCurve CongruenceSubgroup UpperHalfPlane OggCES.J1.Dilation
open OggCES.J1.Cuspidal CongruenceFourier
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

/-- The exponent vector for the single modular unit E_g^(12N). -/
def singlePower (N g i : ℕ) : ℤ := if i=g then 12*(N:ℤ) else 0

omit [NeZero N] in
theorem singlePower_lattice {g : ℕ} (hg : g ∈ indices N) : YangLattice N (singlePower N g) := by
  have eval (w : ℕ → ℤ) : moment N w (singlePower N g) = w g*(12*(N:ℤ)) := by
    simp [moment,singlePower,mul_ite,hg]
  constructor
  · change 12 ∣ moment N (fun _ ↦ 1) (singlePower N g)
    rw [eval,one_mul]
    exact dvd_mul_right _ _
  · change (N:ℤ) ∣ moment N (fun i ↦ (i:ℤ)^2) (singlePower N g)
    rw [eval]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem singlePower_product {g : ℕ} (hg : g ∈ indices N) (z : ℍ) :
    product N (NeZero.pos N) (singlePower N g) z = (factor N (NeZero.pos N) g z)^(12*N) := by
  classical
  rw [product,Finset.prod_eq_single_of_mem g hg (fun i _ ne ↦ by simp [singlePower,ne])]
  rw [singlePower,if_pos rfl,show 12*(N:ℤ) = ((12*N:ℕ):ℤ) by push_cast; rfl,zpow_natCast]

theorem singlePower_infinityOrder {g : ℕ} (hg : g ∈ indices N) :
    infinityOrder N (singlePower N g) = bernoulliNumerator N g := by
  have nz : 12*(N:ℤ) ≠ 0 := mul_ne_zero (by decide) (by exact_mod_cast NeZero.ne N)
  simp [infinityOrder,singlePower,mul_ite,hg,Int.mul_ediv_cancel _ nz]

open P2MW.S_ModularCurve_SiegelUnit_prod_siegelFun_pow_specialLinearGroup_smul.SiegelTransport in
/-- A Γ₀(N) matrix with upper-left entry a sends E_g^(12N) to E_{ag}^(12N)
for every characteristic g, including the nonunits modulo N. -/
theorem factor_power_slash (g : ℕ) (γ : SL(2,ℤ)) (mem : γ ∈ Gamma0 N) (z : ℍ) :
    (factor N (NeZero.pos N) g (γ • z))^(12*N) =
      (factor N (NeZero.pos N) (((g:ℤ)*(γ 0 0) : ℤ) : ZMod N).val z)^(12*N) := by
  let hn := NeZero.pos N
  have hγ : γ ∈ Gamma0 (N*1) := by simpa only [Nat.mul_one] using mem
  obtain ⟨δ,⟨_,rel⟩,_⟩ := dilation_existsUnique hn γ hγ
  obtain ⟨μ,hμ,law⟩ := siegelFun_specialLinearGroup_smul N δ
  let t := dilatePoint N hn z
  obtain ⟨ζ,hζ,red⟩ := exists_siegelFun_eq_mul_reduced N ((g:ℤ)*γ 0 0) ((g:ℤ)*((N:ℤ)*γ 0 1)) t
  have bz : (((((g:ℤ)*((N:ℤ)*γ 0 1) : ℤ) : ZMod N).val : ℤ)) = 0 := by simp
  rw [bz] at red
  have eqn : factor N hn g (γ • z) = (μ*ζ)*factor N hn (((g:ℤ)*γ 0 0 : ℤ):ZMod N).val z := by
    unfold factor
    rw [CDT.Ihara.dilation_smul hn rel,law (g:ℤ) 0 t]
    simp only [zero_mul,add_zero,rel.1,rel.2.1]
    change -(μ*siegelFun N ((g:ℤ)*γ 0 0) ((g:ℤ)*((N:ℤ)*γ 0 1)) (t:ℂ)) = _
    rw [red]
    ring
  rw [eqn,mul_pow,show (μ*ζ)^(12*N) = 1 from by
    simpa only [Nat.mul_one] using pow_twelve_mul_eq_one N hμ hζ 1,one_mul]

/-- The characteristic-one case of the diamond transformation law. -/
theorem single_factor_slash (γ : SL(2,ℤ)) (mem : γ ∈ Gamma0 N) (z : ℍ) :
    (factor N (NeZero.pos N) 1 (γ • z))^(12*N) =
      (factor N (NeZero.pos N) ((γ 0 0 : ℤ) : ZMod N).val z)^(12*N) := by
  simpa only [Nat.cast_one,one_mul] using factor_power_slash 1 γ mem z

/-- The geometric order of a Yang product at infinity is the Bernoulli sum
in the original width-one coordinate. -/
theorem rationalFunction_infinityOrder (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) (rationalFunction N odd m h).val) =
      infinityOrder N m := by
  rw [infinity_order]
  change (coeffEmb (AlgebraicClosure ℚ) (JFourier.asLaurent ℚ (fourierFraction N m))).order = _
  have transport : (JFourier.asLaurent ℂ (fourierFraction N m)).order =
      (JFourier.asLaurent ℚ (fourierFraction N m)).order := by
    rw [← FourierBaseChange.coefficients_asLaurent,← UpstreamModular.coeffEmb_eq]
    exact order_coeffMap (algebraMap ℚ ℂ).injective _
  rw [show (coeffEmb (AlgebraicClosure ℚ) (JFourier.asLaurent ℚ (fourierFraction N m))).order =
    (JFourier.asLaurent ℚ (fourierFraction N m)).order from order_coeffMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective _,← transport]
  exact CubicDescent.integral_fraction_order _ _ (by simp [integerUnit_val])

end OggCES.J1.Yang

