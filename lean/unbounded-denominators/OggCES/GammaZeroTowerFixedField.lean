module

public import OggCES.TowerGammaZero
public import OggCES.FiniteOrbitFixedField

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal

/-- Every orbit on the full tower factors as a set through a finite principal quotient. -/
theorem modularGroupAction_finite_orbit (x : tower) :
    (Set.range fun g ↦ modularGroupAction g x).Finite := by
  obtain ⟨n, hx⟩ := exists_principal_fixed x
  let _ : NeZero (n:ℕ) := ⟨n.property.ne'⟩
  let _ : Fintype (SL(2,ℤ) ⧸ Gamma n) := Subgroup.fintypeQuotientOfFiniteIndex
  let eval (q : SL(2,ℤ) ⧸ Gamma n) := modularSlash q.out x
  apply (Set.finite_range eval).subset
  rintro _ ⟨g, rfl⟩
  let q : SL(2,ℤ) ⧸ Gamma n := QuotientGroup.mk g⁻¹
  refine ⟨q, modularSlash_eq_of_coset hx ?_⟩
  exact Quotient.out_eq' q

theorem finiteOrbit_fixed_eq (H : Subgroup SL(2,ℤ)) :
    FiniteOrbit.fixed modularGroupAction H = slashFixed H := by
  ext x
  constructor <;> intro h g hg
  · simpa only [modularGroupAction, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv] using h g⁻¹ (H.inv_mem hg)
  · exact h g⁻¹ (H.inv_mem hg)

/-- On the whole arithmetic Fourier tower, the Γ₀(N) fixed field is
generated over the level-one fixed field by the actual element j(Nz). -/
theorem gammaZero_fixed_field {N : ℕ} (hn : 0 < N) :
    slashFixed (Gamma0 N) =
      Subfield.closure ((slashFixed ⊤ : Set tower) ∪ {(dilatedJGenerator N hn).value}) := by
  let a := (dilatedJGenerator N hn).value
  have stab : FiniteOrbit.stabilizer modularGroupAction a = Gamma0 N := by
    ext g
    change modularSlash g⁻¹ (dilatedJGenerator N hn).value = _ ↔ _
    rw [dilatedJ_fixed_iff, Subgroup.inv_mem_iff]
  simpa only [stab, finiteOrbit_fixed_eq] using
    FiniteOrbit.fixed_stabilizer modularGroupAction a (modularGroupAction_finite_orbit a)

end OggCES.J0.CongruenceFourier
