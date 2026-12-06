import OggCES.GammaOneAppendixLattices
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # Additive quotient groups of the projected cusp-order lattices

The membership theorems below identify actual projected Bernoulli orders
with kernels in the free abelian group of orbit coefficients. The quotient
equivalences are the first isomorphism theorem applied to these kernels.
-/

namespace OggCES.J1

namespace Level25

def lattice : AddSubgroup (Fin 3 → ℤ) := ⊤

theorem mem_lattice (v : Fin 3 → ℤ) :
    v ∈ lattice ↔ InProjection ⟨v 0,v 1,v 2⟩ :=
  ⟨fun _ => inProjection _, fun _ => AddSubgroup.mem_top _⟩

theorem quotient_subsingleton : Subsingleton ((Fin 3 → ℤ) ⧸ lattice) :=
  QuotientAddGroup.subsingleton_quotient_top

end Level25

namespace Level49

def character : (Fin 4 → ℤ) →+ ZMod 2 where
  toFun v := ((v 0 + v 1 + v 2 + v 3 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' := by intros; simp; abel

def lattice : AddSubgroup (Fin 4 → ℤ) := character.ker

theorem mem_lattice (v : Fin 4 → ℤ) :
    v ∈ lattice ↔ InProjection ⟨v 0,v 1,v 2,v 3⟩ := by
  rw [inProjection_iff]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

/-- The additive quotient of the projected order lattice at level 49. -/
noncomputable def quotientEquiv : ((Fin 4 → ℤ) ⧸ lattice) ≃+ ZMod 2 := by
  apply QuotientAddGroup.quotientKerEquivOfSurjective character
  intro r
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨![n,0,0,0],?_⟩
  change ((n+0+0+0 : ℤ) : ZMod 2) = (n:ZMod 2)
  simp

end Level49

namespace Level121

def character : (Fin 6 → ℤ) →+ ZMod 25 where
  toFun v := ((obstruction ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩ : ℤ) : ZMod 25)
  map_zero' := by simp [obstruction]
  map_add' := by intros; simp [obstruction]; ring

def lattice : AddSubgroup (Fin 6 → ℤ) := character.ker

theorem mem_lattice (v : Fin 6 → ℤ) :
    v ∈ lattice ↔ InProjection ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩ := by
  rw [inProjection_iff]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 25

/-- The additive quotient of the projected order lattice at level 121. -/
noncomputable def quotientEquiv : ((Fin 6 → ℤ) ⧸ lattice) ≃+ ZMod 25 := by
  apply QuotientAddGroup.quotientKerEquivOfSurjective character
  intro r
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨![0,0,0,0,0,n],?_⟩
  change ((20*0 + 16*0 + 6*0 + 11*0 + 21*0 + n : ℤ) : ZMod 25) = (n:ZMod 25)
  norm_num

end Level121

end OggCES.J1
