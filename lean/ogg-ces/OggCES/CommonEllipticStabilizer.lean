import OggCES.JOrbitUniformization
import OggCES.GammaZeroDescent

/-! # Stabilizers over a common value of the two modular coordinates -/

noncomputable section
namespace OggCES.J0
open UpperHalfPlane ModularGroup Matrix CongruenceSubgroup
open scoped MatrixGroups

private theorem denominator_mul (g h : SL(2,ℤ)) (z : ℍ) :
    denom (g*h : SL(2,ℤ)) z = denom g (h • z : ℍ) * denom h z := by
  have hf : 0 < (h : GL (Fin 2) ℝ).det.val := by simp
  simpa [UpperHalfPlane.σ,hf] using denom_cocycle_σ (g : GL (Fin 2) ℝ) (h : GL (Fin 2) ℝ) z

private theorem conjugate_stabilizer {x z : ℍ} {e : SL(2,ℤ)} (fixed : e • x = x) (eqj : analyticJ x = analyticJ z) :
    ∃ g : SL(2,ℤ), g • z = z ∧ g.val.trace = e.val.trace ∧ denom g z = denom e x := by
  obtain ⟨t,rfl⟩ := (JUniformization.j_eq_iff x z).mp eqj
  let g := t*e*t⁻¹
  have prod : g*t = t*e := by dsimp [g]; group
  refine ⟨g,by rw [← mul_smul,prod,mul_smul,fixed],?_,?_⟩
  · have rot : Matrix.trace g.val = Matrix.trace (t⁻¹*t*e).val :=
      Matrix.trace_mul_cycle t.val e.val t⁻¹.val
    rw [rot,inv_mul_cancel,one_mul]
  · have compare := congrArg (fun h : SL(2,ℤ) ↦ denom h x) prod
    change denom (g*t : SL(2,ℤ)) x = denom (t*e : SL(2,ℤ)) x at compare
    rw [denominator_mul g t x,denominator_mul t e x,fixed,mul_comm (denom t x)] at compare
    exact mul_right_cancel₀ (denom_ne_zero _ _) compare

/-- If both j-coordinates of z equal j(x), a matrix fixing x has a conjugate
which fixes z and belongs to Γ₀(N). The trace and automorphy factor are preserved. -/
theorem common_coordinate_stabilizer {N : ℕ} (np : 0 < N) (x z : ℍ) (e : SL(2,ℤ)) (fixe : e • x = x)
    (first : analyticJ x = analyticJ z) (last : analyticJ x = analyticJ (dilatePoint N np z)) :
    ∃ g : Gamma0 N, g.val • z = z ∧ g.val.val.trace = e.val.trace ∧ denom g.val z = denom e x := by
  obtain ⟨g,fixg,tr,dg⟩ := conjugate_stabilizer fixe first
  obtain ⟨h,_,_,dh⟩ := conjugate_stabilizer fixe last
  have eqn := congrArg Complex.im (dg.trans dh.symm)
  rw [denom_apply,denom_apply] at eqn
  change (((g 1 0 : ℂ)*z + g 1 1).im) = (((h 1 0 : ℂ)*((N:ℂ)*z) + h 1 1).im) at eqn
  simp [Complex.mul_im] at eqn
  have rel : (g 1 0 : ℝ) = (N:ℝ)*(h 1 0 : ℝ) := by
    apply mul_right_cancel₀ z.im_pos.ne'
    linear_combination eqn
  have coeff : g 1 0 = (N:ℤ)*h 1 0 := by exact_mod_cast rel
  exact ⟨⟨g,Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_,coeff⟩)⟩,fixg,tr,dg⟩

end OggCES.J0

