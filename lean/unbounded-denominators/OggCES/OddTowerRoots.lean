module

public import OggCES.OrbitCoreFixedField
public import OggCES.OrbitCompletedReciprocity

/-! Odd-order radicals in the congruence tower of elements of the
arithmetic orbit field already lie in that field. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup
open scoped MatrixGroups

theorem rootOfUnity_fixed {n : ℕ} (hn : 0 < n) {y : tower} (h : y^n = 1) :
    y ∈ slashFixed ⊤ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let m : ℕ+ := ⟨n,hn⟩
  let c := algebraicPhase m
  have prim : IsPrimitiveRoot (HahnSeries.C (c:ℂ) : PuiseuxAmbient) n :=
    (RationalTranslation.phase_primitive hn).map_of_injective (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient))
      HahnSeries.C_injective
  have hval : y.val^n = 1 := by
    change tower.subtype y ^ n = 1
    rw [← map_pow,h,map_one]
  obtain ⟨a,_,eqn⟩ := prim.eq_pow_of_pow_eq_one hval
  have ey : (constantGenerator c).value^a = y := by
    apply Subtype.ext
    change (constantGenerator c).value.val^a = y.val
    rwa [constantGenerator_val]
  exact ey ▸ (slashFixed ⊤).pow_mem (constant_mem_levelOne c) a

theorem odd_root_mem_orbit {n : ℕ} (odd : Odd n) (x : tower) (hx : (x^n).val ∈ orbitTower) :
    x.val ∈ orbitTower := by
  by_cases zero : x = 0
  · simpa only [zero,ZeroMemClass.coe_zero] using orbitTower.zero_mem
  obtain ⟨m,hm⟩ := (mem_orbit_iff_core _).mp hx
  obtain ⟨l,hl⟩ := exists_principal_fixed x
  let t := m*l
  have raised : x^n ∈ coreFixed t := fun g hg ↦ hm g (gammaZeroCore_antitone (dvd_mul_right (m:ℕ) (l:ℕ)) hg)
  have principal : x ∈ principalFixed t := principalFixed_le (dvd_mul_left (l:ℕ) (m:ℕ)) hl
  apply (mem_orbit_iff_core x).mpr
  refine ⟨t,?_⟩
  intro g hg
  let σ := modularSlash g
  let phaseRatio := σ x / x
  have eqn : σ x = phaseRatio*x := (div_mul_cancel₀ _ zero).symm
  have unit : phaseRatio^n = 1 := by
    change (σ x / x)^n = 1
    rw [div_pow, ← map_pow, raised g hg, div_self (pow_ne_zero _ zero)]
  obtain ⟨k,hk⟩ := odd
  have hn : 0 < n := by omega
  have fixes : σ phaseRatio = phaseRatio := rootOfUnity_fixed hn unit g trivial
  have prod : phaseRatio^2*x = x := calc
    phaseRatio^2*x = phaseRatio*(phaseRatio*x) := by ring
    _ = σ (phaseRatio*x) := by rw [map_mul,fixes,← eqn]
    _ = σ (σ x) := congrArg σ eqn.symm
    _ = modularSlash (g^2) x := by rw [pow_two,modularSlash_mul]
    _ = x := principal (g^2) (gammaZeroCore_square hg)
  have two : phaseRatio^2 = 1 := mul_right_cancel₀ zero (prod.trans (one_mul x).symm)
  have one : phaseRatio = 1 := by
    rw [hk,pow_add,pow_mul,two,one_pow,one_mul,pow_one] at unit
    exact unit
  simpa only [one,one_mul] using eqn

/-- The determinant conjugation law applies to any such odd-order root
in the full tower, without choosing a new Galois action on the root. -/
theorem odd_root_reciprocity {n : ℕ} (odd : Odd n) (x : tower) (hx : (x^n).val ∈ orbitTower)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (s : completedGroup) :
    let y : orbitTower := ⟨x.val, odd_root_mem_orbit odd x hx⟩
    orbitGalois σ (orbitCompletedSlash s y) =
      orbitCompletedSlash (determinantTwist σ s) (orbitGalois σ y) :=
  orbit_completed_reciprocity σ s _

end OggCES.J0.CongruenceFourier

