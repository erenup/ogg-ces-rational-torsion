import OggCES.OrbitSquareReciprocity

/-! A congruence radical of a rational Γ₀(N)-function is itself
Γ₀(N)-invariant for every prime ℓ ≥ 5. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup
open scoped MatrixGroups

theorem rational_power_modular_root {N ℓ : ℕ} (hn : 0 < N) (hp : ℓ.Prime) (large : 5 ≤ ℓ)
    (x : tower) (z : IntegralFourier.jField N) (power : x^ℓ = (rationalFixedEmbedding N z).val) :
    x ∈ slashFixed (Gamma0 N) := by
  have fixedPower := ((gammaZero_rational_fixed hn (x^ℓ)).mpr ⟨z,power.symm⟩).2
  have invariant : x^ℓ ∈ slashFixed (Gamma0 N) := power.symm ▸ (rationalFixedEmbedding N z).property
  have cor : x^ℓ ∈ coreFixed (⟨N,hn⟩ : ℕ+) := fun g hg ↦ invariant g ((Gamma0 N).normalCore_le hg)
  have inside := odd_root_mem_orbit (hp.odd_of_ne_two (by omega)) x (coreFixed_le_orbit ⟨N,hn⟩ cor)
  let y : orbitTower := ⟨x.val,inside⟩
  have ey : Subfield.inclusion orbitTower_le y = x := rfl
  obtain ⟨l,hl⟩ := exists_principal_fixed x
  let m : ℕ+ := ⟨N*ℓ*(l:ℕ),Nat.mul_pos (Nat.mul_pos hn hp.pos) l.property⟩
  have dN : N ∣ (m:ℕ) := (dvd_mul_right N ℓ).trans (dvd_mul_right _ _)
  have dl : ℓ ∣ (m:ℕ) := (dvd_mul_left ℓ N).trans (dvd_mul_right _ _)
  obtain ⟨σ,_,t,_,_,cycl,_,_,cov⟩ := exists_inner_fourth_power m dN hp large dl
  have fixed : orbitGalois σ (y^ℓ) = y^ℓ := Subtype.ext (fixedPower σ)
  have hym : Subfield.inclusion orbitTower_le y ∈ principalFixed m :=
    principalFixed_le (dvd_mul_left (l:ℕ) (N*ℓ)) hl
  have hσ := orbitGalois_mem_principalFixed σ hym
  rw [← ey]
  exact root_fixed_of_square_covariance hp large y σ t (by rwa [map_pow,ey]) fixed cycl
    (fun g _ ↦ (cov g).2 y hσ)

end OggCES.J0.CongruenceFourier
