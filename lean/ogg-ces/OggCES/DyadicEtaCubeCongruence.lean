import OggCES.EtaCubeJacobiCharacter
import OggCES.CubicDiscriminantPair
import OggCES.MeromorphicModularity

/-! # Congruence modularity of the cubed eta quotient at odd levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup CongruenceFourier TraceCongruence CubicCharacter CubicDescent
  UpperHalfPlane ModularForm TernaryUnits Function Filter
open scoped MatrixGroups Topology Manifold

/-- The weight-zero eta quotient used to twist descent in residue characteristic two. -/
def cubeEta (t : ℕ) (z : ℍ) : ℂ := etaRatio t z ^ 3

theorem cubeEta_holomorphic {t : ℕ} (tp : 0 < t) : MDiff (cubeEta t) := by
  let r := fun d ↦ ((3 : ℕ) : ℤ) * pair 1 t d
  have one := Nat.mem_divisors.mpr ⟨one_dvd t, tp.ne'⟩
  have top := Nat.mem_divisors.mpr ⟨dvd_refl t, tp.ne'⟩
  have shape (z : ℍ) : etaProduct t r z = cubeEta t z := by
    simpa only [r, cubeEta, etaRatio, Nat.cast_one, one_mul, zpow_natCast] using
      pair_product one top ((3 : ℕ) : ℤ) z
  exact (funext shape) ▸ etaProduct_holomorphic t r

theorem cubeEta_ne_zero {t : ℕ} (tp : 0 < t) (z : ℍ) : cubeEta t z ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (eta_ne_zero z.im_pos) (eta_ne_zero (dilatePoint t tp z).im_pos))

/-- The principal subgroup of level 4t kills both the quartic and Jacobi factors. -/
theorem cubeEta_principal {t : ℕ} [NeZero t] (odd : Odd t) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma (4 * t)) (z : ℍ) : cubeEta t (g • z) = cubeEta t z := by
  have ht := Gamma_mem.mp (gamma_anti (dvd_mul_left t 4) hg)
  let a : Gamma0 t := ⟨g, Gamma0_mem.mpr ht.2.2.1⟩
  have diag : diagonalUnit t a = 1 := Units.ext ht.2.2.2
  have qu := quartic_principal (gamma_anti (dvd_mul_right 4 t) hg)
  have quart : etaSixCharacter a.val = 1 := by
    apply Units.ext
    change Complex.I ^ (quarticExponent g).val = 1
    simp only [qu, ZMod.val_zero, pow_zero]
  have act := eta_cube_jacobi_transformation odd a z
  change etaRatio t (a.val • z) ^ 3 = etaRatio t z ^ 3
  simpa only [etaCubeJacobiCharacter, MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, quart, one_zpow, diag, map_one, one_mul, Units.val_one] using act

/-- At every odd level the cubed eta quotient is an actual congruence
meromorphic function. At the cusps its eighth power is a discriminant quotient. -/
theorem cubeEta_congruence {t : ℕ} [NeZero t] (odd : Odd t) : IsCongruenceMeromorphicFunction (cubeEta t) := by
  have tp := NeZero.pos t
  obtain ⟨_, ⟨j, shape, _⟩, _, _, _⟩ := discriminant_pair_unit tp (dvd_refl t)
  let F := cubeEta t
  have analytic (z : ℍ) : AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (cubeEta_holomorphic tp)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have power (z : ℍ) : F z ^ 8 = (j.f z)⁻¹ := by
    rw [shape]
    change (etaRatio t z ^ 3) ^ 8 = ((eta ((t : ℂ) * z) / eta z) ^ 24)⁻¹
    rw [← pow_mul, ← inv_pow, inv_div]
    rfl
  let m := 4 * t
  have mp : 0 < m := Nat.mul_pos (by decide) tp
  let : NeZero m := ⟨mp.ne'⟩
  refine ⟨⟨m, mp, fun g hg ↦ funext fun z ↦ by simpa [SL_slash_apply] using cubeEta_principal odd hg z⟩,
    fun z ↦ (analytic z).meromorphicAt, fun g ↦ ?_⟩
  have normal : MeromorphicNFOn (F ∘ ofComplex) {w : ℂ | 0 < w.im} := fun w hw ↦ (analytic ⟨w, hw⟩).meromorphicNFAt
  have cusps (a : SL(2, ℤ)) : ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w
      ((fun z : ℍ ↦ ((F ∘ ofComplex) ^ 8) (z : ℂ)) ∣[(0 : ℤ)] a) := by
    obtain ⟨w, hw, R, mer, val⟩ := j.modular.2.2 a
    refine ⟨w, hw, R⁻¹, mer.inv, fun z ↦ ?_⟩
    simpa only [SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.pow_apply, Pi.inv_apply,
      Function.comp_apply, ofComplex_apply, power] using congrArg Inv.inv (val z)
  have result := meromorphicRoot_at_all_cusps (R := F ∘ ofComplex) (f := (F ∘ ofComplex) ^ 8)
    (by decide : 0 < 8) normal (fun _ ↦ Filter.EventuallyEq.rfl) (inferInstance : (Gamma m).FiniteIndex)
    (fun a ha z ↦ by simpa using cubeEta_principal odd ha z) cusps g
  simpa only [Function.comp_apply, ofComplex_apply] using result

end OggCES.J0.DyadicCharacter

