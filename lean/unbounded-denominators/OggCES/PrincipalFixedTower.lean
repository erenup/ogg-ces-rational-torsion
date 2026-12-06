module

public import OggCES.TowerModularAction

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup TraceCongruence
open scoped MatrixGroups
attribute [local instance] Gamma_normal


/-- Elements invariant under every element of the specified subgroup. -/
def slashFixed (H : Subgroup SL(2,ℤ)) : Subfield tower where
  carrier := {x | ∀ g ∈ H, modularSlash g x = x}
  zero_mem' _ _ := map_zero _
  one_mem' _ _ := map_one _
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  mul_mem' ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  neg_mem' ha g hg := by rw [map_neg, ha g hg]
  inv_mem' _ ha g hg := by rw [map_inv₀, ha g hg]

def principalFixed (n : ℕ+) := slashFixed (Gamma n)

theorem principalFixed_le {n m : ℕ+} (d : (n:ℕ) ∣ (m:ℕ)) : principalFixed n ≤ principalFixed m :=
  fun _ hx g hg ↦ hx g (gamma_anti d hg)

theorem exists_principal_fixed (x : tower) : ∃ n, x ∈ principalFixed n := by
  let F := ⨆ n, principalFixed n
  have all : Subfield.closure (Set.range TowerGenerator.value) ≤ F := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm, inv⟩ := i.modular.1
    apply (le_iSup principalFixed (⟨m,hm⟩ : ℕ+))
    intro g hg
    rw [modularSlash_value]
    exact TowerGenerator.value_eq_of_function_eq _ _ (inv g hg)
  rw [TowerGenerator.generate] at all
  have hx := all (Subfield.mem_top x)
  apply (Subfield.mem_iSup_of_directed ?_).mp hx
  intro n m
  exact ⟨n*m, principalFixed_le (dvd_mul_right _ _), principalFixed_le (dvd_mul_left _ _)⟩

theorem modularSlash_eq_of_coset {n : ℕ+} {g h : SL(2,ℤ)} {x : tower}
    (hx : x ∈ principalFixed n) (eq : QuotientGroup.mk' (Gamma n) g = QuotientGroup.mk' _ h) :
    modularSlash g x = modularSlash h x := by
  have mem : g / h ∈ Gamma n := QuotientGroup.eq_iff_div_mem.mp eq
  have e := hx (g/h) mem
  calc
    modularSlash g x = modularSlash ((g/h)*h) x := by rw [div_mul_cancel]
    _ = modularSlash h x := by rw [modularSlash_mul, e]

theorem modularSlash_mem_principalFixed (g : SL(2,ℤ)) {n : ℕ+} {x : tower}
    (hx : x ∈ principalFixed n) : modularSlash g x ∈ principalFixed n := by
  intro h hh
  rw [← modularSlash_mul]
  apply modularSlash_eq_of_coset hx
  rw [map_mul]
  have zero : QuotientGroup.mk' (Gamma n) h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
  rw [zero, mul_one]

end OggCES.J0.CongruenceFourier
