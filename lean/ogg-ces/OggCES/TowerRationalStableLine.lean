import OggCES.TowerFiniteCoefficientOrbit

/-! # Descent of a Galois-stable line in the full Fourier tower -/

noncomputable section
namespace OggCES.J0.CongruenceFourier
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

theorem tower_galois_constant (σ : GalQ) (c : algebraicConstants) :
    towerGalois σ (constantGenerator c).value = (constantGenerator (σ c)).value := by
  apply Subtype.ext
  rw [towerGalois_val, constantGenerator_val, constantGenerator_val]
  change coefficientEquiv _ (HahnSeries.C (c : ℂ)) = _
  exact (HahnSeries.map_single (Γ := ℚ) (a := 0) (r := (c : ℂ)) (complexLift σ).toRingHom.toZeroHom).trans
    (congrArg (fun z : ℂ ↦ (HahnSeries.C z : PuiseuxAmbient)) (complexLift_agrees σ c))

/-- If a nonzero tower element spans a coefficient-Galois-stable line over a subfield
containing the algebraic constants, the same line has a nonzero rational-coefficient
generator. A finite sum of distinct conjugates has a nonzero prescribed coefficient. -/
theorem rational_generator_of_stable_line (F : Subfield tower)
    (constants : ∀ c : algebraicConstants, (constantGenerator c).value ∈ F)
    (k : tower) (nk : k ≠ 0) (stable : ∀ σ : GalQ, towerGalois σ k / k ∈ F) :
    ∃ y : tower, y ≠ 0 ∧ y/k ∈ F ∧ ∀ σ : GalQ, towerGalois σ y = y := by
  classical
  let q := k.val.order
  let c := towerCoefficient k q
  let u := (constantGenerator c⁻¹).value * k
  have nc : (c : ℂ) ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr (fun h ↦ nk (Subtype.ext h))
  have coeff : towerCoefficient u q = 1 := by
    apply Subtype.ext
    change ((constantGenerator c⁻¹).value.val * k.val).coeff q = 1
    rw [constantGenerator_val, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    exact inv_mul_cancel₀ nc
  let T := (finite_tower_galois_orbit u).toFinset
  have mem (z : tower) : z ∈ T ↔ ∃ σ : GalQ, towerGalois σ u = z := Set.Finite.mem_toFinset _
  have nonempty : T.Nonempty := ⟨_, (mem _).mpr ⟨1, rfl⟩⟩
  have perm (σ : GalQ) : T.image (towerGalois σ) = T := by
    ext z
    rw [Finset.mem_image, mem]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨τ, rfl⟩ := (mem _).mp hw
      exact ⟨σ*τ, congrArg (fun a : tower ≃+* tower ↦ a u) (map_mul towerGalois σ τ)⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨_, (mem _).mpr ⟨σ⁻¹*τ, rfl⟩, ?_⟩
      change (towerGalois σ * towerGalois (σ⁻¹*τ)) u = _
      rw [← map_mul, mul_inv_cancel_left]
  let y := ∑ z ∈ T, z
  have fixed (σ : GalQ) : towerGalois σ y = y := by
    change towerGalois σ (∑ z ∈ T, z) = _
    rw [map_sum]
    calc
      _ = ∑ z ∈ T.image (towerGalois σ), z :=
        (Finset.sum_image (f := id) (g := towerGalois σ) (fun a _ b _ e ↦ (towerGalois σ).injective e)).symm
      _ = _ := by rw [perm]
  have val (z : tower) (hz : z ∈ T) : z.val.coeff q = 1 := by
    obtain ⟨σ, rfl⟩ := (mem _).mp hz
    exact congrArg Subtype.val ((towerGalois_coeff σ u q).trans (by rw [coeff, map_one]))
  have count : y.val.coeff q = T.card := by
    change (tower.subtype (∑ z ∈ T, z)).coeff q = _
    rw [map_sum, HahnSeries.coeff_sum]
    calc
      _ = ∑ _z ∈ T, (1 : ℂ) := Finset.sum_congr rfl val
      _ = _ := by simp
  have ny : y ≠ 0 := by
    intro h
    have e : (T.card : ℂ) = 0 := count.symm.trans (by rw [h]; rfl)
    exact (Nat.cast_ne_zero.mpr nonempty.card_pos.ne') e
  refine ⟨y, ny, ?_, fixed⟩
  change (∑ z ∈ T, z)/k ∈ F
  rw [Finset.sum_div]
  apply F.sum_mem
  intro z hz
  obtain ⟨σ, rfl⟩ := (mem _).mp hz
  simpa only [u, map_mul, tower_galois_constant, mul_div_assoc] using
    F.mul_mem (constants (σ c⁻¹)) (stable σ)

end OggCES.J0.CongruenceFourier

