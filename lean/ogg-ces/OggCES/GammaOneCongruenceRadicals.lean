import OggCES.GammaOneBoundedCuspRoots
import OggCES.GammaOneHolomorphicClearing
import OggCES.CDTIntegerTheorem

/-! # Ordinary and translated congruence radicals on the actual arithmetic X₁ tower -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier PadicDisc OggCES.J1.Fourier
open UpperHalfPlane Filter Function
open scoped Topology

/-- A congruence radical whose interior power is a representative of a given tower
value satisfies the exact power equation in the common arithmetic Fourier tower. -/
theorem tower_power_of_cusp_root {n : ℕ} (a : tower)
    (R : CuspRoot n ((towerRepresentative a).f ∘ ofComplex)) (h : R.inField) :
    ∃ y : tower, y^n = a := by
  obtain ⟨cong,Y,rep⟩ := h
  let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,fun z : ℍ ↦ R.root z,cong,Y.val,rep⟩
  let z : ℍ := ⟨Complex.I,by simp⟩
  refine ⟨i.value,(interiorGerm z).injective ?_⟩
  rw [map_pow,interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [R.power z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t eqn pos
  change R.root ((ofComplex t : ℍ) : ℂ)^n = (towerRepresentative a).f (ofComplex t)
  simpa only [ofComplex_apply_of_im_pos pos,Pi.pow_apply,comp_apply] using eqn

/-- On X₁(N), a vanishing Euler pattern gives a congruence radical of the original
function. Support on multiples of r gives a congruence radical of its translation
quotient. Both statements include all arithmetic primes and all positive levels. -/
theorem congruence_radicals_of_pattern (N ℓ r : ℕ) [NeZero N] [Fact ℓ.Prime] (hr : 0 < r)
    (f : (x1FunctionField N)ˣ) (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val)) :
    let a := (towerEmbedding N f.val).val
    (Fourier.pattern N ℓ (.ofMul f) = 0 → ∃ y : tower, y^ℓ = a) ∧
      ((∀ m > 0, ¬ r ∣ m → Fourier.pattern N ℓ (.ofMul f) m = 0) →
        ∃ y : tower, y^ℓ = rationalShift hr a / a) := by
  obtain ⟨G,hG⟩ := exists_rational_expansion (Fourier.fraction N f.val) ((map_ne_zero _).mpr f.ne_zero)
  obtain ⟨M⟩ := normalized_cusp_model N f hG
  obtain ⟨⟨R⟩,⟨T⟩⟩ := cuspRoots_of_geometric_divisor N ℓ r (Fact.out : ℓ.Prime).pos hr f orders
  obtain ⟨A,an,clear⟩ := holomorphic_root_clearings N ℓ (Fact.out : ℓ.Prime).pos hr f M R T
  have cdt (E : IntermediateField ℚ ℂ) [NumberField E] : NumberFieldCDT E.val :=
    OggCES.CDT.WeakFields.numberFieldCDT E.val
  constructor
  · intro zero
    obtain ⟨P,pn,dv,bnd⟩ := bounded_ordinary_cusp f orders hG M R zero A an
    exact tower_power_of_cusp_root _ R (R.inField_of_clearing cdt P pn bnd (clear P pn dv).1)
  · intro support
    obtain ⟨P,pn,dv,bnd⟩ := bounded_translated_cusp f orders hG M hr T support A an
    exact tower_power_of_cusp_root _ T (T.inField_of_translated_clearing cdt hr P pn bnd (clear P pn dv).2)

end OggCES.J1.Cuspidal

