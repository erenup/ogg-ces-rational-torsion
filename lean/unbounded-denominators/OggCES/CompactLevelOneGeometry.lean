module
public import OggCES.CompactCuspidalPrimary

/-! The two chart rings of the normalized level-one curve and its intrinsic
degree-zero divisor class group. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CompactLevelOne
open AlgebraicGeometry GlobalTate NormalizedCharts CompactWeil CompactChart
  FourierGalois IsDedekindDomain Polynomial
open scoped Polynomial IntermediateField
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable (k : Type) [Field k] [CharZero k]
local notation "E" => field k 1 one_ne_zero
local notation "A" => affineRing k 1 one_ne_zero
local notation "B" => reciprocalChart k 1 one_ne_zero
local notation "X₁" => model k 1 one_ne_zero
local notation "∞₁" => infinity k 1 one_ne_zero
local notation "z" => normalizedCoordinate k (parameter k 1 one_ne_zero)⁻¹

theorem base_surjective : Function.Surjective (rationalBase k 1 one_ne_zero) := by
  intro x
  have hx : x.val ∈ k⟮j k⟯ := by
    simpa only [field,JFourier.generatedField,IntegralFourier.substitute_one,Set.pair_eq_singleton] using x.property
  obtain ⟨y,hy⟩ := (coord k).surjective ⟨x.val,hx⟩
  refine ⟨y,Subtype.ext ?_⟩
  change ((coord k y : k⟮j k⟯) : LaurentSeries k) = x.val
  exact congrArg Subtype.val hy

private theorem full_chart {P S T E' : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [Field T] [Algebra P T] [IsFractionRing P T] [Field E'] [Algebra P E']
    [Algebra T E'] [IsScalarTower P T E'] [CommRing S] [Algebra P S] [Module.Finite P S]
    [Algebra S E'] [IsScalarTower P S E'] (h : Function.Surjective (algebraMap T E'))
    (i : Function.Injective (algebraMap S E')) : Function.Surjective (algebraMap P S) := by
  let e : T ≃ₐ[P] E' := AlgEquiv.ofBijective (IsScalarTower.toAlgHom P T E')
    ⟨(algebraMap T E').injective,h⟩
  let : IsFractionRing P E' := IsFractionRing.of_algEquiv e
  intro s
  have hs : IsIntegral P (algebraMap S E' s) :=
    (Algebra.IsIntegral.isIntegral (R := P) s).map (IsScalarTower.toAlgHom P S E')
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hs
  exact ⟨p,i ((IsScalarTower.algebraMap_apply P S E' p).symm.trans hp)⟩

theorem finite_polynomial_surjective : Function.Surjective (algebraMap k[X] A) :=
  full_chart (T := RatFunc k) (base_surjective k) (IsFractionRing.injective A E)

theorem affine_pid : IsPrincipalIdealRing A :=
  IsPrincipalIdealRing.of_surjective (algebraMap k[X] A) (finite_polynomial_surjective k)

theorem affine_picard_trivial : Subsingleton (CommRing.Pic A) := by
  let : IsPrincipalIdealRing A := affine_pid k
  infer_instance

section Reciprocal
local instance invA : Algebra (RatFunc k) E := ReciprocalNormDegree.invRatAlg k 1 one_ne_zero
local instance invP : Algebra k[X] E := ReciprocalNormDegree.invPolyAlg k 1 one_ne_zero
local instance invB : Algebra k[X] B := ReciprocalNormDegree.invRingAlg k 1 one_ne_zero
local instance invF : Module.Finite k[X] B := ReciprocalNormDegree.invFiniteRing k 1 one_ne_zero
local instance invU : Algebra B E := ReciprocalNormDegree.inverseToField k 1 one_ne_zero
local instance invT : IsScalarTower k[X] (RatFunc k) E := ReciprocalNormDegree.invTowerRat k 1 one_ne_zero
local instance invT' : IsScalarTower k[X] B E := ReciprocalNormDegree.invTowerRing k 1 one_ne_zero
local instance invFrac : IsFractionRing B E := ReciprocalNormDegree.invFraction k 1 one_ne_zero
local instance invD : IsDedekindDomain B := ReciprocalNormDegree.invDedekind k 1 one_ne_zero

theorem reciprocal_polynomial_surjective :
    Function.Surjective (ReciprocalNormDegree.polynomialToRing k 1 one_ne_zero) :=
  @full_chart k[X] B (RatFunc k) E _ _ _ _ _ _ _ (invP k) (invA k) (invT k) _ (invB k) (invF k) (invU k) (invT' k)
    ((base_surjective k).comp (ReciprocalRatFunc.sigma k).surjective) (IsFractionRing.injective B E)

theorem boundary_unique (x : closedPoints X₁) (hx : x.val ∉ Set.range (affineOpen k 1 one_ne_zero)) :
    x = ∞₁ := by
  obtain ⟨v,rfl⟩ := exists_inversePoint k 1 one_ne_zero x hx
  obtain ⟨w,hw⟩ := exists_inversePoint k 1 one_ne_zero ∞₁ (infinity_outside k 1 one_ne_zero)
  rw [← hw]
  apply congrArg (inversePoint k 1 one_ne_zero)
  apply HeightOneSpectrum.ext
  apply Ideal.comap_injective_of_surjective _ (reciprocal_polynomial_surjective k)
  have eqn (u : HeightOneSpectrum B) (h : (inversePoint k 1 one_ne_zero u).val ∉ Set.range (affineOpen k 1 one_ne_zero)) :
      u.under k[X] = ReciprocalRatFunc.origin k :=
    (under_origin_iff k 1 one_ne_zero (ReciprocalNormDegree.polynomialToRing_X k 1 one_ne_zero) u).mp
      ((boundary_iff k 1 one_ne_zero u).mp h)
  exact congrArg HeightOneSpectrum.asIdeal ((eqn v hx).trans (eqn w (by rw [hw]; exact infinity_outside k 1 one_ne_zero)).symm)

end Reciprocal

theorem boundary_eq_single (d : Weil X₁) (h : d ∈ boundary k 1 one_ne_zero) :
    d = sectionDegree k 1 one_ne_zero (d ∞₁) := by
  classical
  ext x
  change d x = Finsupp.single ∞₁ (d ∞₁) x
  by_cases hx : x = ∞₁
  · simp [hx]
  · rw [Finsupp.single_eq_of_ne hx]
    exact (mem_boundary_iff k 1 one_ne_zero d).mp h x <| Classical.byContradiction fun e ↦
      hx (boundary_unique k x e)

/-- Every actual degree-zero Weil divisor class on the normalized compact
level-one curve is zero, over every characteristic-zero coefficient field. -/
theorem degree_zero_trivial : Subsingleton (degreeZeroClasses k 1 one_ne_zero) := by
  let : Subsingleton (CommRing.Pic A) := affine_picard_trivial k
  refine ⟨fun c e ↦ ?_⟩
  suffices h : ∀ x : degreeZeroClasses k 1 one_ne_zero, x = 0 from (h c).trans (h e).symm
  intro x
  have hx : x ∈ boundaryClasses 1 one_ne_zero k := Subsingleton.elim ((classRestriction k 1 one_ne_zero) x.val) 0
  obtain ⟨d,hd,hb,he⟩ := (mem_boundaryClasses_iff 1 one_ne_zero k x).mp hx
  have q := boundary_eq_single k d hb
  have zero : d ∞₁ = 0 := by
    have h := congrArg (degree (modelToConstants k 1 one_ne_zero)) q
    rw [degree_section] at h
    exact h.symm.trans hd
  rw [zero,map_zero] at q
  rw [q,map_zero] at he
  exact Subtype.ext he.symm

/-- The actual rational Fourier open divisor at level one is surjective. -/
theorem fourier_divisor_surjective : Function.Surjective (FourierDivisor.openDivisor (N := 1) one_ne_zero) := by
  apply AddMonoidHom.range_eq_top.mp
  rw [← AffinePicard.fourier_kernel]
  let : Subsingleton (CommRing.Pic (affineRing ℚ 1 one_ne_zero)) := affine_picard_trivial ℚ
  exact top_unique fun _ _ ↦ Subsingleton.elim _ _

theorem fourier_factorization (n : ℕ) : OggCES.UnitFactorization (FourierDivisor.openDivisor (N := 1) one_ne_zero) n := by
  intro f y hy
  obtain ⟨g,rfl⟩ := fourier_divisor_surjective y
  exact ⟨f - n • g,g,by simp [hy],(sub_add_cancel _ _).symm⟩

end OggCES.J0.CompactLevelOne
