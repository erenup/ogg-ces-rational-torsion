import OggCES.GammaOnePrimePowerYangReduction

/-! # Rational cusp-orbit bounds and coordinates on degree-zero divisors -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable {N : ℕ} [NeZero N]
local notation "I" => {a : ℕ // a ∈ indices N}
local notation "G" => arithmeticGalois (x1FunctionField N)

/-- Representatives for at most one more orbit than there are signed indices
give integral coordinates. The omitted orbit coefficient is forced by degree. -/
theorem hasCuspCoordinates_of_orbit_cover (v : Option I → GeometricPlace N)
    (cover : ∀ w : GeometricPlace N, w.ord (geometricJ N) < 0 →
      ∃ i : Option I, ∃ σ : GaloisGroup, G σ • v i = w) : HasCuspCoordinates N := by
  classical
  let C : invariantPoleDivisors N →+ (I → ℤ) :=
    { toFun := fun D i ↦ D.val.val (v (some i))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨C,(injective_iff_map_eq_zero C).mpr ?_⟩
  intro D zero
  let A := D.val.val
  have vanish (i : I) : A (v (some i)) = 0 := congrFun zero i
  have same (w : GeometricPlace N) (hw : w ∈ A.support) : A w = A (v none) := by
    have nz := Finsupp.mem_support_iff.mp hw
    have pole : w.ord (geometricJ N) < 0 := by
      by_contra! e
      exact nz (D.property.1 w e)
    obtain ⟨i,σ,hi⟩ := cover w pole
    have eqn := SemilinearAut.divisor_smul_apply_smul (G σ) A (v i)
    rw [show G σ • A = A from D.property.2 σ,hi] at eqn
    cases i with
    | none => exact eqn
    | some i => exact False.elim (nz (eqn.trans (vanish i)))
  have deg : (∑ w ∈ A.support, A w) = 0 := by
    have h : A.degree = 0 := D.val.property
    change (∑ w ∈ A.support, A w * (w.deg : ℤ)) = 0 at h
    simpa only [geometric_place_degree,Nat.cast_one,mul_one] using h
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at deg
  apply Subtype.ext
  apply Subtype.ext
  ext w
  change A w = 0
  by_contra nz
  have mem := Finsupp.mem_support_iff.mpr nz
  have card : (A.support.card : ℤ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨w,mem⟩
  exact nz ((same w mem).trans ((mul_eq_zero.mp deg).resolve_left card))

end OggCES.J1.Cuspidal

