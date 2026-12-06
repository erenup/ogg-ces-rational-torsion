import OggCES.ComplexLevelModuli
import Mathlib.Topology.Algebra.Group.Quotient

/-! The actual homomorphism of complex period tori associated to a
Γ₀(N) lattice chain, with its cyclic kernel of exact order N. -/

section
noncomputable section
namespace OggCES.J0.Periods
open Function UpperHalfPlane Matrix CongruenceSubgroup Polynomial
open scoped MatrixGroups Polynomial
attribute [local instance] PlaneNormalization.polynomialOnPlane

abbrev torus (n : ℕ) (z : ℍ) := ℂ ⧸ lattice n z

theorem level_le (n : ℕ) (z : ℍ) : lattice n z ≤ lattice 1 z :=
  fun _ ⟨a,b,_,h⟩ ↦ ⟨a,b,one_dvd _,h⟩

theorem level_eq_dilated (n : ℕ) (hn : 0<n) (z : ℍ) : lattice n z=lattice 1 (dilatePoint n hn z) := by
  ext x
  constructor
  · rintro ⟨_,b,⟨a,rfl⟩,rfl⟩
    exact ⟨a,b,one_dvd _,by simp only [period,dilatePoint,Int.cast_mul,Int.cast_natCast]; ring⟩
  · rintro ⟨a,b,_,rfl⟩
    exact ⟨n*a,b,dvd_mul_right _ _,by simp only [period,dilatePoint,Int.cast_mul,Int.cast_natCast]; ring⟩

def cyclicMap (n : ℕ) (z : ℍ) : torus n z →+ torus 1 z :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℂ) (level_le n z)

theorem cyclicMap_surjective (n : ℕ) (z : ℍ) : Surjective (cyclicMap n z) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (lattice 1 z) y
  exact ⟨QuotientAddGroup.mk' _ x,rfl⟩

theorem cyclicMap_continuous (n : ℕ) (z : ℍ) : Continuous (cyclicMap n z) := by
  apply continuous_quot_lift
  exact continuous_quot_mk

def generator (n : ℕ) (z : ℍ) : torus n z := QuotientAddGroup.mk' _ (z:ℂ)

theorem generator_annihilator (n : ℕ) (z : ℍ) (k : ℤ) : k • generator n z=0 ↔ (n:ℤ)∣k := by
  change k • QuotientAddGroup.mk' _ (z:ℂ)=0 ↔ _
  rw [← map_zsmul]
  change (QuotientAddGroup.mk (k • (z:ℂ)) : torus n z)=0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  simpa [period,zsmul_eq_mul] using period_mem n z k 0

theorem generator_order (n : ℕ) (z : ℍ) : addOrderOf (generator n z)=n := by
  have h (k : ℕ) : k • generator n z=0 ↔ n∣k := by exact_mod_cast generator_annihilator n z (k:ℤ)
  exact Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((h n).mpr dvd_rfl))
    ((h _).mp (addOrderOf_nsmul_eq_zero _))

theorem cyclic_kernel (n : ℕ) (z : ℍ) : (cyclicMap n z).ker=AddSubgroup.zmultiples (generator n z) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (lattice n z) y
    have zero : QuotientAddGroup.mk' (lattice 1 z) x=0 := hy
    obtain ⟨a,b,_,rfl⟩ := (QuotientAddGroup.eq_zero_iff x).mp zero
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨a,?_⟩
    change a • QuotientAddGroup.mk' _ (z:ℂ) = _
    rw [← map_zsmul]
    apply QuotientAddGroup.eq.mpr
    refine ⟨0,b,dvd_zero _,?_⟩
    simp [period,zsmul_eq_mul]
  · apply AddSubgroup.zmultiples_le.mpr
    change QuotientAddGroup.mk' (lattice 1 z) (z:ℂ)=0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨1,0,one_dvd _,by simp [period]⟩

theorem plane_point_cyclic_tori (n : ℕ) [NeZero n] (hn : 0<n) (a b : ℂ) :
    ((minpoly ℂ[X] (PlaneNormalization.second ℂ n hn.ne')).map (evalRingHom a)).IsRoot b ↔
    ∃ z : ℍ, analyticJ z=a ∧ analyticJ (dilatePoint n hn z)=b ∧
      lattice n z=lattice 1 (dilatePoint n hn z) ∧
      Surjective (cyclicMap n z) ∧ Continuous (cyclicMap n z) ∧
      (cyclicMap n z).ker=AddSubgroup.zmultiples (generator n z) ∧ addOrderOf (generator n z)=n := by
  rw [modular_plane_point_iff hn]
  exact ⟨fun ⟨z,za,zb⟩ ↦ ⟨z,za,zb,level_eq_dilated n hn z,cyclicMap_surjective n z,
    cyclicMap_continuous n z,cyclic_kernel n z,generator_order n z⟩, fun ⟨z,za,zb,_⟩ ↦ ⟨z,za,zb⟩⟩

end OggCES.J0.Periods
