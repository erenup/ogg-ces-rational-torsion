import OggCES.GammaOneYangCuspParameters

/-! # Nonvanishing leading units for nontrivial Siegel characteristics -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J0 UpperHalfPlane Function
open P2MW.S_ModularCurve_SiegelUnit_exists_isIntegral_hasSum_siegelFun.ModularCurve.SiegelUnit.SEXP1
open P2MW.S_ModularCurve_SiegelUnit_prod_siegelFun_pow_specialLinearGroup_smul.SiegelTransport

private theorem zeta_ne_one_of_not_dvd {N : ℕ} (np : 0<N) {s : ℤ} (h : ¬ (N:ℤ) ∣ s) : zeta N s ≠ 1 := by
  intro eqn
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp eqn
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  have nz : (2*Real.pi*Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have val : (s:ℂ) = (N:ℂ)*(k:ℂ) := by
    apply mul_right_cancel₀ nz
    linear_combination (div_eq_iff nn).mp hk
  exact h ⟨k,by exact_mod_cast val⟩

/-- Every nontrivial integral Siegel characteristic has a convergent local
parameter with nonzero leading coefficient, including the case of zero first residue. -/
theorem siegel_leading_parameter (N : ℕ) [NeZero N] (r s : ℤ) (nontriv : ¬ ((N:ℤ) ∣ r ∧ (N:ℤ) ∣ s)) :
    let g := (r % (N:ℤ)).toNat
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧ ∀ z : ℍ,
      ModularCurve.siegelFun N r s (z:ℂ) =
        (Periodic.qParam ((N*(12*N) : ℕ) : ℝ) z)^bernoulliNumerator N g *
          U (Periodic.qParam ((N*(12*N) : ℕ) : ℝ) z) := by
  let g := (r % (N:ℤ)).toNat
  have np : (0:ℤ)<N := by exact_mod_cast NeZero.pos N
  have ge : (g:ℤ)=r % (N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ np.ne')
  have gn : g < N := by exact_mod_cast ge.trans_lt (Int.emod_lt_of_pos _ np)
  have shift : (g:ℤ)+(r/(N:ℤ))*(N:ℤ)=r := by rw [ge,Int.emod_add_ediv_mul]
  obtain ⟨V,an,V0,values⟩ := siegel_reduced_leading_parameter (NeZero.pos N) g gn s
  have nz : V 0 ≠ 0 := by
    rw [V0]
    apply mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    split_ifs with z
    · have dr : (N:ℤ) ∣ r := Int.dvd_of_emod_eq_zero ((congrArg (fun k : ℕ ↦ (k:ℤ)) z).symm.trans ge).symm
      exact sub_ne_zero.mpr (zeta_ne_one_of_not_dvd (NeZero.pos N) (fun ds ↦ nontriv ⟨dr,ds⟩)).symm
    · exact one_ne_zero
  let C := (dR N s)^(r/(N:ℤ))
  refine ⟨fun q ↦ C*V q,analyticAt_const.mul an,mul_ne_zero (zpow_ne_zero _ (dR_ne_zero N s)) nz,fun z ↦ ?_⟩
  have e := siegelFun_add_int_mul_fst N (g:ℤ) s z (r/(N:ℤ))
  rw [shift,values] at e
  exact e.trans (mul_left_comm _ _ _)

end OggCES.J1.Yang

