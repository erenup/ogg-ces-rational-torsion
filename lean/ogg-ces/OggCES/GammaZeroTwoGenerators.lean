import OggCES.GammaZeroThreeGenerators
import OggCES.DyadicModularCharacter

/-! # The two integral generators of Γ₀(2) -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

/-- The elliptic matrix with rows (1,−1) and (2,−1). -/
def ellipticTwo : Gamma0 2 := lowerGenerator 2 * (translation 2)⁻¹

theorem ellipticTwo_sq : ellipticTwo^2 = negativeId 2 := by decide

private theorem coset_transition {G : Type*} [Group G] (K : Subgroup G) (r g v x : G)
    (h : r*g*v⁻¹ ∈ K) : (x*g)*v⁻¹ ∈ K ↔ x*r⁻¹ ∈ K := by
  rw [show (x*g)*v⁻¹ = (x*r⁻¹)*(r*g*v⁻¹) by group, K.mul_mem_cancel_right h]

/-- In SL₂(ℤ) the three right cosets represented by 1, S and ST are
permuted by S and T. Restricting to Γ₀(2) leaves the identity coset. -/
theorem gammaZeroTwo_generators : Subgroup.closure {translation 2, ellipticTwo} = ⊤ := by
  let H := Subgroup.closure {translation 2, ellipticTwo}
  let K := H.map (Gamma0 2).subtype
  let R : SL(2,ℤ) := ellipticTwo.val
  let U := S*T
  have tH : translation 2 ∈ H := Subgroup.subset_closure (by simp)
  have rH : ellipticTwo ∈ H := Subgroup.subset_closure (by simp)
  have tk : T ∈ K := ⟨translation 2, tH, rfl⟩
  have rk : R ∈ K := ⟨ellipticTwo, rH, rfl⟩
  let covered (x : SL(2,ℤ)) := x*(1 : SL(2,ℤ))⁻¹ ∈ K ∨ x*S⁻¹ ∈ K ∨ x*U⁻¹ ∈ K
  let stab : Subgroup SL(2,ℤ) := {
    carrier := {g | ∀ x, covered (x*g) ↔ covered x}
    one_mem' := fun _ ↦ by simp
    mul_mem' := fun {g h} (fg : ∀ x, covered (x*g) ↔ covered x) (fh : ∀ x, covered (x*h) ↔ covered x) x ↦
      by rw [← mul_assoc, fh, fg]
    inv_mem' := fun {g} (f : ∀ x, covered (x*g) ↔ covered x) x ↦ by simpa using (f (x*g⁻¹)).symm }
  have sfix : S ∈ stab := by
    intro x
    have h1 : S*S*(1 : SL(2,ℤ))⁻¹ ∈ K := by
      rw [show S*S*(1 : SL(2,ℤ))⁻¹ = R*R by decide]
      exact K.mul_mem rk rk
    have h2 : 1*S*S⁻¹ ∈ K := by simp
    have h3 : U*S*U⁻¹ ∈ K := by
      rw [show U*S*U⁻¹ = T⁻¹*R*T by decide]
      exact K.mul_mem (K.mul_mem (K.inv_mem tk) rk) tk
    change covered (x*S) ↔ covered x
    dsimp only [covered]
    rw [coset_transition K S S 1 x h1, coset_transition K 1 S S x h2, coset_transition K U S U x h3]
    tauto
  have tfix : T ∈ stab := by
    intro x
    have h1 : 1*T*(1 : SL(2,ℤ))⁻¹ ∈ K := by simpa using tk
    have h2 : U*T*S⁻¹ ∈ K := by
      rw [show U*T*S⁻¹ = (R*T)⁻¹ by decide]
      exact K.inv_mem (K.mul_mem rk tk)
    have h3 : S*T*U⁻¹ ∈ K := by change U*U⁻¹ ∈ K; simp
    change covered (x*T) ↔ covered x
    dsimp only [covered]
    rw [coset_transition K 1 T 1 x h1, coset_transition K U T S x h2, coset_transition K S T U x h3]
    tauto
  have total : (⊤ : Subgroup SL(2,ℤ)) ≤ stab := by
    rw [← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact sfix
    · exact tfix
  have ksub : K ≤ Gamma0 2 := by rintro _ ⟨a, _, rfl⟩; exact a.property
  apply top_unique
  intro g _
  have all := (show ∀ x, covered (x*g.val) ↔ covered x from total (Subgroup.mem_top g.val)) 1
  have cover : covered g.val := by simpa using all.mpr (Or.inl (by simp))
  have reject (v : SL(2,ℤ)) (h : v ∉ Gamma0 2) (mem : g.val*v⁻¹ ∈ K) : False :=
    h ((Gamma0 2).inv_mem_iff.mp ((Gamma0 2).mul_mem_cancel_left g.property |>.mp (ksub mem)))
  rcases cover with h | h | h
  · obtain ⟨a, ha, e⟩ := (show g.val ∈ K by simpa using h)
    exact (show a = g from Subtype.ext e) ▸ ha
  · exact (reject S (fun e ↦ (by decide : ¬ ((S 1 0 : ℤ) : ZMod 2) = 0) (Gamma0_mem.mp e)) h).elim
  · exact (reject U (fun e ↦ (by decide : ¬ ((U 1 0 : ℤ) : ZMod 2) = 0) (Gamma0_mem.mp e)) h).elim

end OggCES.J0.DyadicCharacter

