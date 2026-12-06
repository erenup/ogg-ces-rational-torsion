import OggCES.TowerRationalStableLine
import OggCES.DyadicDilationSquareDescent

/-! # Rational Fourier coefficients for both factors of a stable eigen-square -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CongruenceFourier CongruenceSubgroup
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

/-- A rational twisted function admits a rational choice of both factors once the Galois
ratios of its square factor lie in the lower fixed field. -/
theorem rationalize_eigen_square {M : ℕ} (x v k : tower) (nv : v ≠ 0) (nk : k ≠ 0)
    (θ : Gamma0 M →* Mu) (fac : x = v*k^2)
    (law : ∀ g : Gamma0 M, modularGroupAction g.val v = (towerMu (θ g)).val * v)
    (rat : ∀ σ : GalQ, towerGalois σ x = x)
    (stable : ∀ σ : GalQ, towerGalois σ k / k ∈ slashFixed (Gamma0 M)) :
    ∃ v' y : tower, v' ≠ 0 ∧ y ≠ 0 ∧ x = v'*y^2 ∧
      (∀ g : Gamma0 M, modularGroupAction g.val v' = (towerMu (θ g)).val * v') ∧
      (∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ v'.val = v'.val) ∧
      (∀ σ : GalQ, towerGalois σ y = y) := by
  have constants (c : algebraicConstants) : (constantGenerator c).value ∈ slashFixed (Gamma0 M) :=
    fun g _ ↦ constant_mem_levelOne c g (Subgroup.mem_top g)
  obtain ⟨y, ny, low, fix⟩ := rational_generator_of_stable_line _ constants k nk stable
  let v' := x / y^2
  have nx := fac ▸ mul_ne_zero nv (pow_ne_zero 2 nk)
  have shape : v' = v / (y/k)^2 := by
    change x / y^2 = _
    rw [fac, div_pow, div_div_eq_mul_div]
  have lowFixed (g : Gamma0 M) : modularGroupAction g.val (y/k) = y/k :=
    low g.val⁻¹ ((Gamma0 M).inv_mem g.property)
  have fixed (σ : GalQ) : towerGalois σ v' = v' := by
    change towerGalois σ (x/y^2) = _
    rw [map_div₀, map_pow, rat, fix]
  refine ⟨v', y, div_ne_zero nx (pow_ne_zero _ ny), ny, (div_mul_cancel₀ _ (pow_ne_zero _ ny)).symm,
    ?_, rational_coefficients_of_galois_fixed fixed, fix⟩
  intro g
  rw [shape, map_div₀, map_pow, lowFixed, law, mul_div_assoc]

end OggCES.J0.DyadicCohomology

