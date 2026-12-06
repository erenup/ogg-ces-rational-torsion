import OggCES.DyadicPureFactorRigidity
import OggCES.DyadicDeterminantEta

/-! # The quotient of two coefficient conjugates of the normalized square factor -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier CubicCharacter
open scoped MatrixGroups
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

/-- The complementary eta character and the absence of a quadratic character on the
local special linear group force the Galois ratio into the lower fixed field. -/
theorem normalized_factor_ratio_fixed {r e M m : ℕ} [Fact r.Prime] [NeZero m] (he : 0 < e)
    (odd : Odd r) (dvd : M ∣ m) (cop : r.Coprime m) (x v k : tower) (nv : v ≠ 0) (nk : k ≠ 0)
    (hv : v ∈ principalFixed (principalLevel r e m)) (hk : k ∈ principalFixed (principalLevel r e m))
    (fac : x = v*k^2) (rat : ∀ σ : GalQ, towerGalois σ x = x)
    (vlocal : ∀ g : Gamma0 M, g.val ∈ Gamma m → modularGroupAction g.val v = v)
    (η : Gamma0 M →* Mu)
    (kother : ∀ g : Gamma0 M, g.val ∈ Gamma (r^e) → modularGroupAction g.val k = (towerMu (η g)).val*k)
    (co : ∀ (σ : GalQ) (g h : Gamma0 M),
      determinantConjugate (levelDeterminant (principalLevel r e m) σ) g.val h.val →
      muTransport (complexLift σ).toRingEquiv (η g) = η h) (σ : GalQ) :
    towerGalois σ k / k ∈ slashFixed (Gamma0 M) := by
  let n := principalLevel r e m
  have dm : m ∣ (n : ℕ) := dvd_mul_left .. 
  have dr : r^e ∣ (n : ℕ) := dvd_mul_right ..
  let t := towerGalois σ k / k
  have nt : t ≠ 0 := div_ne_zero ((map_ne_zero _).mpr nk) nk
  have ht : t ∈ principalFixed n := (principalFixed n).div_mem (towerGalois_mem_principalFixed σ hk) hk
  have squares : t^2 = v / towerGalois σ v := by
    change (towerGalois σ k / k)^2 = _
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero _ nk) ((map_ne_zero _).mpr nv)).mpr
    rw [mul_comm ((towerGalois σ) k ^ 2)]
    calc
      _ = towerGalois σ x := by rw [fac, map_mul, map_pow]
      _ = _ := (rat σ).trans fac
  apply fixed_of_pure_components he odd dvd cop t nt ht
  · intro h hh
    obtain ⟨g, rel⟩ := exists_backward_level_lift n.property (dvd.trans dm) (levelDeterminant n σ) h
    have hg := (det_relation_principal dm rel).mpr hh
    have act : towerGalois σ (modularGroupAction g.val v) = modularGroupAction h.val (towerGalois σ v) :=
      full_reciprocity_at_level σ rel.inv hv
    rw [vlocal g hg] at act
    rw [squares, map_div₀, vlocal h hh, ← act]
  · intro h hh
    obtain ⟨g, rel⟩ := exists_backward_level_lift n.property (dvd.trans dm) (levelDeterminant n σ) h
    have hg := (det_relation_principal dr rel).mpr hh
    have act : towerGalois σ (modularGroupAction g.val k) = modularGroupAction h.val (towerGalois σ k) :=
      full_reciprocity_at_level σ rel.inv hk
    rw [kother g hg, map_mul, tower_galois_mu, co σ g h rel] at act
    change modularGroupAction h.val (towerGalois σ k/k) = _
    rw [map_div₀, ← act, kother h hh, mul_div_mul_comm, div_self (towerMu (η h)).ne_zero, one_mul]

end OggCES.J0.DyadicCohomology

