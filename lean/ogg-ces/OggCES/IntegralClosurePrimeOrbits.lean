import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite

/-! Prime orbits in an integral closure for a possibly infinite Galois extension. -/

section
noncomputable section
namespace OggCES.J0.IntegralClosurePrimeOrbits
open scoped Pointwise Topology
variable (A B K E : Type) [CommRing A] [CommRing B] [Field K] [Field E]
  [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E] [Algebra A B]
  [Algebra K E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A K E]
  [IsIntegrallyClosed A] [IsIntegralClosure B A E] [gal : IsGalois K E]

local instance algebraic : Algebra.IsAlgebraic K E := gal.to_normal.toIsAlgebraic
local instance : Algebra.IsIntegral K E := (algebraic K E).isIntegral
local notation "Γ" => Gal(E/K)

theorem transitive (v w : Ideal B) [v.IsPrime] [w.IsPrime] (h : v.under A = w.under A) :
    ∃ σ : Γ, v.map (galRestrict A K E B σ) = w := by
  let : MulSemiringAction Γ B := IsIntegralClosure.MulSemiringAction A K E B
  let : SMulCommClass Γ A B := ⟨fun σ a b ↦ (galRestrict A K E B σ).toLinearEquiv.map_smul a b⟩
  let : Algebra.IsInvariant A B Γ := ⟨fun b hb ↦ by
    obtain ⟨k,hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K) (algebraMap B E b)).mpr
      (fun σ ↦ (algebraMap_galRestrict_apply A σ b).symm.trans (congrArg (algebraMap B E) (hb σ)))
    have hi : IsIntegral A b := IsIntegralClosure.isIntegral A E b
    rw [← isIntegral_algebraMap_iff (IsFractionRing.injective B E), ← hk,
      isIntegral_algebraMap_iff (algebraMap K E).injective] at hi
    obtain ⟨a,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply A B E,
      (FaithfulSMul.algebraMap_injective B E).eq_iff] at hk
    exact ⟨a,hk⟩⟩
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let : ContinuousSMul Γ B := continuousSMul_iff_stabilizer_isOpen.mpr fun b ↦ by
    convert stabilizer_isOpen_of_isIntegral (K:=K) (algebraMap B E b) using 1
    ext σ
    change galRestrict A K E B σ b = b ↔ σ (algebraMap B E b) = algebraMap B E b
    rw [← algebraMap_galRestrict_apply A σ b]
    exact (IsFractionRing.injective B E).eq_iff.symm
  obtain ⟨σ,hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Γ) v w h
  exact ⟨σ,hσ.symm⟩

end OggCES.J0.IntegralClosurePrimeOrbits
