import OggCES.DyadicJShiftInterior
import OggCES.DyadicEtaTransformation

/-! # The order-two elliptic point attached to a square root of −1 -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane ModularGroup Matrix CongruenceSubgroup CongruenceFourier
  EisensteinSeries ModularForm
open scoped MatrixGroups

/-- At a fixed point with denominator i, weight six forces E₆ to vanish. -/
theorem j_at_elliptic_fixed {g : SL(2,ℤ)} {z : ℍ} (fix : g • z = z) (den : denom g z = Complex.I) :
    analyticJ z = 1728 := by
  have e := (ModularForm.slash_action_eq'_iff _ _ _ _).mp (congrFun (E₆.slash_action_eq' _ ⟨g,rfl⟩) z)
  have trans : E₆ (g • z) = denom g z ^ 6 * E₆ z := by simpa [denom_apply] using e
  rw [fix,den,show 6=2*3 by decide,pow_mul,Complex.I_sq] at trans
  have zero : E₆ z = 0 := by linear_combination (norm := ring_nf) trans / 2
  apply sub_eq_zero.mp
  rw [j_sub_1728,zero]
  simp

/-- For an integral lift a of a root of −1 modulo N, the point (a+i)/N
is fixed by the matrix with rows (a,−(a²+1)/N) and (N,−a). -/
theorem elliptic_point_of_root {N : ℕ} (np : 0 < N) {x : ZMod N} (root : x^2 = -1) :
    ∃ (z : ℍ) (g : Gamma0 N), g.val • z = z ∧ denom g.val z = Complex.I ∧
      analyticJ z = 1728 ∧ deriv (meromorphicRootMobius g.val) (z:ℂ) = -1 := by
  let a : ℤ := x.cast
  have dv : (N:ℤ) ∣ a^2+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simp [a,root]
  obtain ⟨k,hk⟩ := dv
  let g : SL(2,ℤ) := ⟨!![a,-k; (N:ℤ),-a],by
    rw [Matrix.det_fin_two_of]
    linear_combination -hk⟩
  have hg : g ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change (((N:ℕ):ℤ):ZMod N) = 0
    simp
  let w : ℍ := ⟨(a:ℂ)+Complex.I,by simp⟩
  let z := dividePoint np w
  have ez : (z:ℂ) = ((a:ℂ)+Complex.I)/(N:ℂ) := rfl
  have n0 : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
  have nz : (N:ℂ)*(z:ℂ) = (a:ℂ)+Complex.I := by
    rw [ez]; field_simp
  have d : (N:ℂ)*(z:ℂ) + ((-a:ℤ):ℂ) = Complex.I := by rw [nz]; push_cast; ring
  have den : denom g z = Complex.I := by
    rw [denom_apply]
    simpa [g] using d
  have eqc : (a:ℂ)^2+1 = (N:ℂ)*(k:ℂ) := by exact_mod_cast hk
  have fixed : g • z = z := by
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    have expr : ((a:ℂ)*(z:ℂ)-(k:ℂ))/((N:ℂ)*(z:ℂ)-(a:ℂ)) = (z:ℂ) := by
      rw [show (N:ℂ)*(z:ℂ)-(a:ℂ) = Complex.I by rw [nz]; ring]
      apply (div_eq_iff Complex.I_ne_zero).mpr
      rw [ez]
      field_simp [n0]
      linear_combination eqc - Complex.I_sq
    simpa [g,sub_eq_add_neg] using expr
  have det : (g : GL (Fin 2) ℝ).val.det = 1 := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ g).det:ℝ) = _
    rw [Matrix.SpecialLinearGroup.det_mapGL]
    rfl
  refine ⟨z,⟨g,hg⟩,fixed,den,j_at_elliptic_fixed fixed den,?_⟩
  change deriv (fun q : ℂ ↦ (((g:GL (Fin 2) ℝ) • ofComplex q : ℍ):ℂ)) (z:ℂ) = (-1:ℂ)
  rw [deriv_smul (det ▸ zero_lt_one) z,det,den,Complex.I_sq]
  norm_num

end OggCES.J0.DyadicCharacter

