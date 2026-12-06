module
public import OggCES.FiniteArithmeticFourierOrbit
public import OggCES.OddTowerRoots

/-! A finitely generated field stable under both actions, containing the
actual lower-coordinate radicand and a root of its parabolic quotient. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup
open scoped MatrixGroups

abbrev orbitIntoTower := Subfield.inclusion orbitTower_le

def orbitGeometric : SL(2,ℤ) →* (orbitTower ≃+* orbitTower) where
  toFun g := RingEquiv.ofRingHom (orbitRightSlash g⁻¹) (orbitRightSlash g)
    (by apply RingHom.ext; intro x; apply orbitIntoTower.injective
        change orbitIntoTower (orbitRightSlash g⁻¹ (orbitRightSlash g x)) = _
        rw [orbitRightSlash_inclusion,orbitRightSlash_inclusion,← modularSlash_mul,mul_inv_cancel,modularSlash_one]; rfl)
    (by apply RingHom.ext; intro x; apply orbitIntoTower.injective
        change orbitIntoTower (orbitRightSlash g (orbitRightSlash g⁻¹ x)) = _
        rw [orbitRightSlash_inclusion,orbitRightSlash_inclusion,← modularSlash_mul,inv_mul_cancel,modularSlash_one]; rfl)
  map_one' := by
    apply RingEquiv.ext; intro x; apply orbitIntoTower.injective
    change orbitIntoTower (orbitRightSlash (1:SL(2,ℤ))⁻¹ x) = _
    rw [inv_one,orbitRightSlash_inclusion,modularSlash_one]; rfl
  map_mul' g h := by
    apply RingEquiv.ext; intro x; apply orbitIntoTower.injective
    change orbitIntoTower (orbitRightSlash (g*h)⁻¹ x) = orbitIntoTower (orbitRightSlash g⁻¹ (orbitRightSlash h⁻¹ x))
    rw [mul_inv_rev,orbitRightSlash_inclusion,orbitRightSlash_inclusion,orbitRightSlash_inclusion,modularSlash_mul]

theorem orbitGeometric_inclusion (g : SL(2,ℤ)) (x : orbitTower) :
    orbitIntoTower (orbitGeometric g x) = modularGroupAction g (orbitIntoTower x) :=
  orbitRightSlash_inclusion _ _

theorem descend_core_le {M r : ℕ} : (Gamma0 (r*M)).normalCore ≤ descentSubgroup M r := by
  intro g h
  exact ⟨(Gamma0 M).normalCore_le (gammaZeroCore_antitone (dvd_mul_left M r) h),
    (gammaZeroCore_entries (gammaZeroCore_antitone (dvd_mul_right r M) h)).1⟩

theorem supported_x_in_orbit {M r : ℕ} (hm : 0 < M) (hr : 0 < r) {x : tower}
    (hx : x ∈ slashFixed (descentSubgroup M r)) : x.val ∈ orbitTower :=
  coreFixed_le_orbit ⟨r*M,Nat.mul_pos hr hm⟩ (fun g hg ↦ hx g (descend_core_le hg))

structure FiniteArithmeticSupport where
  points : Set orbitTower
  finite : points.Finite
  geo : ∀ g : SL(2,ℤ), Set.MapsTo (orbitGeometric g) points points
  arith : ∀ σ, Set.MapsTo (orbitGalois σ) points points

namespace FiniteArithmeticSupport

def ofPoints (S : Finset orbitTower) : FiniteArithmeticSupport where
  points := ⋃ x ∈ (S:Set orbitTower), jointOrbit x
  finite := S.finite_toSet.biUnion (fun x _ ↦ jointOrbit_finite x)
  geo g _ h := by
    obtain ⟨x,hx,ha⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨x,hx,slash_mem_jointOrbit ha g⁻¹⟩
  arith σ _ h := by
    obtain ⟨x,hx,ha⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨x,hx,galois_mem_jointOrbit ha σ⟩

theorem mem_ofPoints {S : Finset orbitTower} {x : orbitTower} (h : x ∈ S) :
    x ∈ (ofPoints S).points := Set.mem_iUnion₂.mpr ⟨x,h,self_mem_jointOrbit x⟩

abbrev field (S : FiniteArithmeticSupport) := Subfield.closure S.points

end FiniteArithmeticSupport

/-- Both elements of the supported Kummer equation belong to one finite
set of generators stable under all modular and coefficient actions. -/
theorem supported_finite_equation_of_criteria {M ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hm : 0 < M) (hr : 0 < r) (odd : Odd ℓ) (a : IntegralFourier.jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (PadicDisc.fourierUnit ℓ a nz)) m = 0) :
    let t := towerDivide hr (rationalFixedEmbedding (r*M) a).val
    ∃ (S : FiniteArithmeticSupport) (x b : orbitTower), orbitIntoTower x = t ∧
      x ∈ S.points ∧ b ∈ S.points ∧ b^ℓ = orbitGeometric ModularGroup.T x / x ∧
      (∀ g ∈ descentSubgroup M r, orbitGeometric g x = x) ∧ (∀ σ, orbitGalois σ x = x) := by
  classical
  let t := towerDivide hr (rationalFixedEmbedding (r*M) a).val
  obtain ⟨ht,fix,b,pow⟩ := supported_parabolic_data_of_criteria crit hm hr a nz divisor supported
  let x : orbitTower := ⟨t.val,supported_x_in_orbit hm hr ht⟩
  have tx : orbitIntoTower x = t := rfl
  have p : (b^ℓ).val ∈ orbitTower := by
    rw [pow]
    exact orbitTower.div_mem (orbitTower_modular _ x) x.property
  let y : orbitTower := ⟨b.val,odd_root_mem_orbit odd b p⟩
  let S : Finset orbitTower := {x,y}
  refine ⟨.ofPoints S,x,y,tx,FiniteArithmeticSupport.mem_ofPoints (by simp [S]),
    FiniteArithmeticSupport.mem_ofPoints (by simp [S]),?_,?_,fun σ ↦ Subtype.ext (fix σ)⟩
  · apply orbitIntoTower.injective
    rw [map_pow,map_div₀,orbitGeometric_inclusion,tx]
    exact pow
  · intro g hg
    apply orbitIntoTower.injective
    rw [orbitGeometric_inclusion,tx]
    exact ht g⁻¹ ((descentSubgroup M r).inv_mem hg)

theorem supported_finite_equation (cdt : TraceCongruence.IntegerCDT) {M ℓ r : ℕ} [Fact ℓ.Prime]
    (hm : 0 < M) (hr : 0 < r) (odd : Odd ℓ) (a : IntegralFourier.jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (PadicDisc.fourierUnit ℓ a nz)) m = 0) :
    let t := towerDivide hr (rationalFixedEmbedding (r*M) a).val
    ∃ (S : FiniteArithmeticSupport) (x b : orbitTower), orbitIntoTower x = t ∧
      x ∈ S.points ∧ b ∈ S.points ∧ b^ℓ = orbitGeometric ModularGroup.T x / x ∧
      (∀ g ∈ descentSubgroup M r, orbitGeometric g x = x) ∧ (∀ σ, orbitGalois σ x = x) :=
  supported_finite_equation_of_criteria (.ofIntegerCDT ℓ cdt) hm hr odd a nz divisor supported

end OggCES.J0.CongruenceFourier
