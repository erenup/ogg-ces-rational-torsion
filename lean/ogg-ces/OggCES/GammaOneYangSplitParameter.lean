import OggCES.GammaOneSiegelLeadingUnit
import OggCES.EtaCusps

/-! # Analytic leading terms of the dilated Yang factors at an arbitrary cusp -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J0 ModularCurve UpperHalfPlane Function
open scoped MatrixGroups

private theorem split_parameter {N : ℕ} {g : SL(2,ℤ)} (s : CuspSplit N g) (w : ℕ) (wp : 0<w) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ z : ℍ, Periodic.qParam w (s.arg z) =
      v*(Periodic.qParam ((w*s.k : ℕ) : ℝ) z)^s.a := by
  refine ⟨Periodic.qParam w ((s.t:ℂ)/s.k),Periodic.qParam_ne_zero _,fun z ↦ ?_⟩
  have nw : (w:ℂ) ≠ 0 := by exact_mod_cast wp.ne'
  have nk : (s.k:ℂ) ≠ 0 := by exact_mod_cast s.kpos.ne'
  simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add,CuspSplit.arg,
    Complex.ofReal_natCast]
  congr 1
  push_cast
  field_simp
  ring

private theorem transformed_characteristic {N i : ℕ} (pos : 0 < i) (small : i < N) (g : SL(2,ℤ)) :
    ¬ ((N:ℤ) ∣ (i:ℤ)*g 0 0 ∧ (N:ℤ) ∣ (i:ℤ)*g 0 1) := by
  rintro ⟨⟨b,up⟩,⟨c,down⟩⟩
  apply (Nat.not_dvd_of_pos_of_lt pos small)
  apply Int.natCast_dvd_natCast.mp
  refine ⟨b*g 1 1-c*g 1 0,?_⟩
  have det := (Matrix.det_fin_two g.val).symm.trans g.property
  linear_combination g 1 1*up - g 1 0*down - (i:ℤ)*det

/-- For a factor Eᵢ at g∞, the leading exponent in a common integral
parameter is obtained from the transformed first characteristic. The analytic
factor remaining after its removal is nonzero at the origin. -/
theorem factor_split_leading {N i : ℕ} [NeZero N] (pos : 0 < i) (small : i < N)
    (g : SL(2,ℤ)) (s : CuspSplit N g) :
    let r := (((i:ℤ)*s.h 0 0)%(N:ℤ)).toNat
    let W := N*(12*N)*s.k
    let b := (s.a:ℤ)*bernoulliNumerator N r
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧ ∀ z : ℍ,
      factor N (NeZero.pos N) i (g • z) = (Periodic.qParam W z)^b * U (Periodic.qParam W z) := by
  let r := (((i:ℤ)*s.h 0 0)%(N:ℤ)).toNat
  let b := bernoulliNumerator N r
  let w := N*(12*N)
  obtain ⟨c,nc,chart⟩ := split_parameter s w (Nat.mul_pos (NeZero.pos N) (Nat.mul_pos (by decide : 0 < 12) (NeZero.pos N)))
  obtain ⟨U,an,nz,rep⟩ := siegel_leading_parameter N ((i:ℤ)*s.h 0 0) ((i:ℤ)*s.h 0 1)
    (transformed_characteristic pos small s.h)
  obtain ⟨μ,mu,law⟩ := siegelFun_specialLinearGroup_smul N s.h
  have mu0 : μ ≠ 0 := fun h ↦ by simp [h] at mu
  let V (q : ℂ) := (-μ*c^b)*U (c*q^s.a)
  have zero : c*(0:ℂ)^s.a = 0 := by rw [zero_pow s.apos.ne',mul_zero]
  have au : AnalyticAt ℂ U (c*(0:ℂ)^s.a) := zero.symm ▸ an
  refine ⟨V,analyticAt_const.mul (au.comp (f:=fun q : ℂ ↦ c*q^s.a) (analyticAt_const.mul (analyticAt_id.pow _))),
    by dsimp only [V]; rw [zero]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr mu0) (zpow_ne_zero _ nc)) nz,fun z ↦ ?_⟩
  have e := law (i:ℤ) 0 (s.arg z)
  simp only [zero_mul,add_zero] at e
  rw [rep,chart] at e
  change -siegelFun N i 0 ((N:ℂ)*(g • z : ℍ)) = _
  rw [← (s.mobius z).1,e]
  let q := Periodic.qParam ((w*s.k : ℕ) : ℝ) z
  change -(μ*((c*q^s.a)^b*U (c*q^s.a))) = q^((s.a:ℤ)*b)*((-μ*c^b)*U (c*q^s.a))
  rw [mul_zpow,← zpow_natCast q s.a,← zpow_mul]
  ring

end OggCES.J1.Yang

