import OggCES.GammaZeroTwoGenerators
import Mathlib.NumberTheory.Modular

/-! # The single noncentral elliptic conjugacy class of Γ₀(2) up to sign -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup UpperHalfPlane CongruenceSubgroup CubicCharacter
open scoped MatrixGroups Modular

private def redTwo : SL(2,ℤ) →* SL(2,ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

private def iClasses : Finset SL(2,ℤ) := {1, -1, S, -S}

private def ellipticClasses (z : ℍ) : Prop :=
  ∀ g : SL(2,ℤ), g • z = z → (redTwo g)^2 = 1 →
    ∃ t : SL(2,ℤ), t*g*t⁻¹ ∈ iClasses

private theorem transport_classes (z : ℍ) (t : SL(2,ℤ)) (h : ellipticClasses (t • z)) :
    ellipticClasses z := by
  intro g fix sqr
  have fix' : (t*g*t⁻¹) • (t • z) = t • z := by simp [mul_smul, fix]
  have sqr' : (redTwo (t*g*t⁻¹))^2 = 1 := by
    rw [map_mul, map_mul, map_inv,
      show ∀ x y : SL(2,ZMod 2), (x*y*x⁻¹)^2=x*y^2*x⁻¹ by intro x y; simp [pow_two, mul_assoc], sqr]
    simp
  obtain ⟨u, hu⟩ := h _ fix' sqr'
  exact ⟨u*t, (show (u*t)*g*(u*t)⁻¹ = u*(t*g*t⁻¹)*u⁻¹ by group) ▸ hu⟩

private theorem elliptic_classes (z : ℍ) : ellipticClasses z := by
  have rho : ellipticClasses ρ := by
    intro g fix sqr
    have cover : ({1, -1, S*T, -(S*T), T⁻¹*S, -(T⁻¹*S)} : Finset SL(2,ℤ)).filter
        (fun h ↦ (redTwo h)^2 = 1) ⊆ iClasses := by decide
    exact ⟨1, by simpa using cover (Finset.mem_filter.mpr ⟨stabilizer_ρ.mp fix, sqr⟩)⟩
  obtain ⟨t, ht⟩ := exists_smul_mem_fd z
  apply transport_classes z t
  by_cases hi : t • z = I
  · rw [hi]
    exact fun g fix _ ↦ ⟨1, by simpa [iClasses] using stabilizer_I.mp fix⟩
  by_cases hr : t • z = ρ
  · rwa [hr]
  by_cases hr' : t • z = (1 : ℝ) +ᵥ ρ
  · rw [hr', ← modular_T_smul]
    exact transport_classes _ T⁻¹ (by simpa using rho)
  intro g fix _
  obtain e | e := stabilizer_of_ne ht fix hi hr hr'
  · exact ⟨1, by simp [e, iClasses]⟩
  · exact ⟨1, by simp [e, iClasses]⟩

private theorem two_square (g : Gamma0 2) : (redTwo g.val)^2 = 1 :=
  (by decide : ∀ m : SL(2,ZMod 2), m 1 0 = 0 → m^2 = 1) _ (Gamma0_mem.mp g.property)

/-- A conjugator taking R₂ back into Γ₀(2) already belongs to Γ₀(2). -/
private theorem conjugator_in_gammaZeroTwo (t : SL(2,ℤ)) (ht : t*ellipticTwo.val*t⁻¹ ∈ Gamma0 2) :
    t ∈ Gamma0 2 := by
  have v : (redTwo (t*ellipticTwo.val*t⁻¹)) 1 0 = 0 := Gamma0_mem.mp ht
  rw [map_mul, map_mul, map_inv] at v
  apply Gamma0_mem.mpr
  exact (by decide : ∀ m : SL(2,ZMod 2),
    (m * redTwo ellipticTwo.val * m⁻¹) 1 0 = 0 → m 1 0 = 0) _ v

/-- Every noncentral element fixing a point of the upper half-plane is conjugate
inside Γ₀(2) to the indicated elliptic generator or its negative. -/
theorem ellipticTwo_conjugacy (g : Gamma0 2) {z : ℍ} (fix : g.val • z = z)
    (one : g.val ≠ 1) (negOne : g.val ≠ -1) :
    ∃ t : Gamma0 2, g.val = t.val*ellipticTwo.val*t.val⁻¹ ∨
      g.val = -(t.val*ellipticTwo.val*t.val⁻¹) := by
  obtain ⟨m, hm⟩ := elliptic_classes z g.val fix (two_square g)
  have move {k : SL(2,ℤ)} (eqn : m*g.val*m⁻¹ = k) : g.val = m⁻¹*k*m := by
    rw [← eqn]
    group
  have noncentral : m*g.val*m⁻¹ = S ∨ m*g.val*m⁻¹ = -S := by
    simp only [iClasses, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact (one (by simpa using move h)).elim
    · exact (negOne (by simpa using move h)).elim
    · exact Or.inl h
    · exact Or.inr h
  let u := (lowerGenerator 1).val
  let t := m⁻¹*u⁻¹
  have base : S = u⁻¹*ellipticTwo.val*u := by decide
  have conjS : m⁻¹*S*m = t*ellipticTwo.val*t⁻¹ := by rw [base]; dsimp [t]; group
  have signed : g.val = t*ellipticTwo.val*t⁻¹ ∨ g.val = -(t*ellipticTwo.val*t⁻¹) := by
    rcases noncentral with h | h
    · exact Or.inl ((move h).trans conjS)
    · exact Or.inr (by simpa [conjS, mul_neg, neg_mul] using move h)
  have mem : t*ellipticTwo.val*t⁻¹ ∈ Gamma0 2 := by
    rcases signed with e | e
    · exact e ▸ g.property
    · apply Gamma0_mem.mpr
      have hg := Gamma0_mem.mp g.property
      rw [e] at hg
      simpa using hg
  exact ⟨⟨t, conjugator_in_gammaZeroTwo t mem⟩, signed⟩

end OggCES.J0.DyadicCharacter

