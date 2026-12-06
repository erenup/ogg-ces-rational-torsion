import OggCES.GammaOneShiftedRootInvariance
import OggCES.GammaOneInvariantRationalRoot

/-! # Prime-level descent for roots of order at least five (Dj1) -/

noncomputable section

namespace OggCES.J1.PrincipalCharacter

open ModularCurve CongruenceSubgroup UpperHalfPlane Filter Function
open OggCES.J0 CongruenceFourier OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups Topology

/-- Construct the divided analytic root and its slash quotients for any positive degree. -/
theorem divided_data_of_translated_root {p ℓ : ℕ} [NeZero p] (hn : 0 < ℓ)
    (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (translated : ∃ v : tower, v^ℓ = rationalShift (NeZero.pos p) (Fourier.towerEmbedding p f.val).val /
      (Fourier.towerEmbedding p f.val).val) :
    let hp := NeZero.pos p
    let a := (Fourier.towerEmbedding p f.val).val
    let j := (towerRepresentative a).divide hp
    ∃ R : PadicDisc.CuspRoot ℓ ((towerRepresentative a).f ∘ ofComplex),
      let S := fun w : ℂ ↦ R.root (w/p)
      j.value ≠ 0 ∧ j.value ∈ slashFixed (shiftedGammaOne p 1) ∧
      (∀ d : SL(2,ℤ), ∃ y : tower, y^ℓ = modularSlash d j.value / j.value) ∧
      MeromorphicNFOn S {w | 0 < w.im} ∧
      (∀ z : ℍ, S^ℓ =ᶠ[𝓝[≠] (z : ℂ)] j.f ∘ ofComplex) ∧
      ∃ z : ℍ, S z ≠ 0 := by
  let hp := NeZero.pos p
  let a := (Fourier.towerEmbedding p f.val).val
  let i := towerRepresentative a
  let j := i.divide hp
  have na : a ≠ 0 := (map_ne_zero ((slashFixed (Gamma1 p)).subtype.comp
    (Fourier.towerEmbedding p))).mpr f.ne_zero
  have value : j.value = towerDivide hp a :=
    (towerDivide_generator hp i).symm.trans (congrArg (towerDivide hp) (representative_value a))
  obtain ⟨R⟩ := cuspRoot_of_tower_orders hn a na (interior_orders_of_geometric p ℓ f.val ord)
  let S := fun w : ℂ ↦ R.root (w/p)
  have normal : MeromorphicNFOn S {w | 0 < w.im} := by
    intro z pos
    exact (R.normal (dividePoint hp ⟨z,pos⟩).im_pos).comp_analyticAt analyticAt_id.div_const
  have nonzero : ∃ z : ℍ, S z ≠ 0 := by
    obtain ⟨z, nz⟩ := R.nonzero
    refine ⟨dilatePoint p hp z, ?_⟩
    change R.root ((dividePoint hp (dilatePoint p hp z) : ℍ) : ℂ) ≠ 0
    rwa [divide_dilatePoint]
  have power (z : ℍ) : S^ℓ =ᶠ[𝓝[≠] (z : ℂ)] j.f ∘ ofComplex := by
    have deriv : HasDerivAt (fun w : ℂ ↦ w/p) (1/p) (z : ℂ) := (hasDerivAt_id _).div_const _
    have near : Tendsto (fun w : ℂ ↦ w/p) (𝓝[≠] (z : ℂ)) (𝓝[≠] ((dividePoint hp z : ℍ) : ℂ)) :=
      deriv.tendsto_nhdsNE (one_div_ne_zero (Nat.cast_ne_zero.mpr hp.ne'))
    filter_upwards [near.eventually (R.power (dividePoint hp z)),
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t e ht
    have pos : 0 < (t/(p:ℂ)).im := (dividePoint hp ⟨t,ht⟩).im_pos
    change R.root (t/p)^ℓ = i.f (dividePoint hp (ofComplex t))
    change R.root (t/p)^ℓ = i.f (ofComplex (t/p)) at e
    rw [e]
    apply congrArg i.f
    apply UpperHalfPlane.ext
    simp only [dividePoint, ofComplex_apply_of_im_pos ht, ofComplex_apply_of_im_pos pos]
  have fixed : j.value ∈ slashFixed (shiftedGammaOne p 1) := by
    rw [value]
    apply divided_shifted_invariant
    simpa only [Nat.mul_one] using (Fourier.towerEmbedding p f.val).property
  have quotients : ∀ d : SL(2,ℤ), ∃ y : tower, y^ℓ = modularSlash d j.value / j.value := by
    rw [value]
    exact slash_quotients_of_translated_root f translated
  exact ⟨R, by rw [value]; exact (map_ne_zero _).mpr na, fixed, quotients, normal, power, nonzero⟩

/-- The divided radicand has an actual meromorphic root obtained from a root
in the original coordinate. All its integral modular translates have radical
quotients in the Fourier tower. This construction works in every characteristic. -/
theorem prime_supported_divided_data {p ℓ : ℕ} [NeZero p] [Fact p.Prime] [Fact ℓ.Prime]
    (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ m>0, ¬p∣m → Fourier.pattern p ℓ (.ofMul f) m=0) :
    let hp := NeZero.pos p
    let a := (Fourier.towerEmbedding p f.val).val
    let j := (towerRepresentative a).divide hp
    ∃ R : PadicDisc.CuspRoot ℓ ((towerRepresentative a).f ∘ ofComplex),
      let S := fun w : ℂ ↦ R.root (w/p)
      j.value ≠ 0 ∧ j.value ∈ slashFixed (shiftedGammaOne p 1) ∧
      (∀ d : SL(2,ℤ), ∃ y : tower, y^ℓ = modularSlash d j.value / j.value) ∧
      MeromorphicNFOn S {w | 0 < w.im} ∧
      (∀ z : ℍ, S^ℓ =ᶠ[𝓝[≠] (z : ℂ)] j.f ∘ ofComplex) ∧
      ∃ z : ℍ, S z ≠ 0 := by
  exact divided_data_of_translated_root (Fact.out : ℓ.Prime).pos f ord
    ((congruence_radicals_of_pattern p ℓ p (NeZero.pos p) f ord).2 off)

/-- At prime level, away from 2, 3 and the level prime, an open divisor
divisible by ℓ and an Euler pattern supported on the multiples of p give
an ℓ-th power up to a nonzero rational constant. -/
theorem prime_supported_rational_radical {p ℓ : ℕ} [NeZero p] [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (big : 5 ≤ ℓ) (different : ℓ ≠ p) (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ m>0, ¬p∣m → Fourier.pattern p ℓ (.ofMul f) m=0) :
    ∃ h : (x1FunctionField p)ˣ, ∃ c : ℚ, c ≠ 0 ∧ f.val = (c : x1FunctionField p)*h.val^ℓ := by
  let hp := NeZero.pos p
  let prime : ℓ.Prime := Fact.out
  let j := (towerRepresentative (Fourier.towerEmbedding p f.val).val).divide hp
  obtain ⟨R, nz, fixed, quotients, normal, power, nonzero⟩ := prime_supported_divided_data f ord off
  let S := fun w : ℂ ↦ R.root (w/p)
  have invariant := shifted_root_invariant large prime big different j nz fixed quotients S normal power nonzero
  apply Fourier.rational_factor_of_invariant_root prime.pos f R
  intro g hg z
  have upper : g ∈ Gamma1 (p*1) := by simpa only [Nat.mul_one] using hg
  obtain ⟨h, ⟨_, rel⟩, _⟩ := dilation_existsUnique hp g (Gamma1_in_Gamma0 _ upper)
  have eqn := invariant h ⟨g,upper,rel⟩ (dilatePoint p hp z)
  rw [← OggCES.CDT.Ihara.dilation_smul hp rel] at eqn
  change R.root ((dividePoint hp (dilatePoint p hp (g • z)) : ℍ) : ℂ) =
    R.root ((dividePoint hp (dilatePoint p hp z) : ℍ) : ℂ) at eqn
  simpa only [divide_dilatePoint] using eqn

end OggCES.J1.PrincipalCharacter

