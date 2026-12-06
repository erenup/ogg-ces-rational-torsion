import OggCES.TateInfinitySection
import OggCES.FourierAffinePicard
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! Weil divisors on the closed points of the smooth compact Fourier curve. -/

section
noncomputable section

namespace OggCES.J0.CompactWeil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts GlobalTate IsDedekindDomain

variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Spec (.of k))

@[instance_reducible] def residueAlgebra (x : X) : Algebra k (X.residueField x) :=
  (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra

/-- The true residue-field degree of a point over the field of constants. -/
def residueDegree (x : X) : ℕ := letI := residueAlgebra f x; Module.finrank k (X.residueField x)

set_option backward.isDefEq.respectTransparency false in
theorem residueDegree_section (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    residueDegree f (s (IsLocalRing.closedPoint k)) = 1 := by
  let x := s (IsLocalRing.closedPoint k)
  let a := Spec.preimage (X.fromSpecResidueField x ≫ f)
  let b := X.descResidueField (Scheme.stalkClosedPointTo s)
  have hab : a ≫ b = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField,hs,Spec.map_id]
  have split (t : k) : b.hom (a.hom t) = t := congrArg (fun g : CommRingCat.of k ⟶ _ ↦ g.hom t) hab
  let := residueAlgebra f x
  let e : k ≃ₐ[k] X.residueField x := AlgEquiv.ofBijective (Algebra.ofId k (X.residueField x))
    ⟨a.hom.injective, fun t ↦ ⟨b.hom t,b.hom.injective (split (b.hom t))⟩⟩
  exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)

abbrev Weil (X : Scheme.{0}) := closedPoints X →₀ ℤ

def degree : Weil X →+ ℤ := Finsupp.weight (R := ℤ) fun x : closedPoints X ↦ (residueDegree f x.val : ℤ)

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

/-- The rational section at infinity as an intrinsic closed point. -/
def infinity : closedPoints (model k N hn) :=
  ⟨InfinitySection.point k N hn (IsLocalRing.closedPoint k),by
    let := InfinitySection.closed_point k N hn
    have h := (InfinitySection.point k N hn).isClosedEmbedding.isClosed_range
    rwa [Set.range_eq_singleton] at h
    exact fun p ↦ congrArg (InfinitySection.point k N hn) (Subsingleton.elim _ _)⟩

theorem degree_infinity : residueDegree (modelToConstants k N hn) (infinity k N hn).val = 1 :=
  residueDegree_section _ _ (InfinitySection.is_section k N hn)

def sectionDegree : ℤ →+ Weil (model k N hn) := Finsupp.singleAddHom (infinity k N hn)

theorem degree_section (z : ℤ) :
    degree (modelToConstants k N hn) (sectionDegree k N hn z) = z := by
  simp [degree,sectionDegree,Finsupp.weight_apply,degree_infinity]

theorem degree_surjective : Function.Surjective (degree (modelToConstants k N hn)) :=
  fun z ↦ ⟨sectionDegree k N hn z,degree_section k N hn z⟩

set_option backward.isDefEq.respectTransparency false in
theorem stalk_dvr_of_chart {X : Scheme.{0}} [IsIntegral X] (R : CommRingCat) [IsDedekindDomain R]
    (nr : ¬ IsField R) (i : Spec R ⟶ X) [IsOpenImmersion i] (p : Spec R)
    (hc : IsClosed {i p}) : IsDiscreteValuationRing (X.presheaf.stalk (i p)) := by
  change PrimeSpectrum R at p
  have pre : i ⁻¹' ({i p} : Set X) = {p} := Set.ext fun _ ↦ i.isOpenEmbedding.injective.eq_iff
  have hm : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp
    (by simpa only [pre] using hc.preimage i.continuous)
  have h0 : p.asIdeal ≠ ⊥ := fun e ↦ nr (Ring.isField_iff_maximal_bot.mpr (e ▸ hm))
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h0 (Localization.AtPrime p.asIdeal)
  let e₀ : Localization.AtPrime p.asIdeal ≃+* (Spec R).presheaf.stalk p :=
    (StructureSheaf.stalkIso (R : Type) p).toRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (e₀.trans (asIso (i.stalkMap p)).symm.commRingCatIsoToRingEquiv)

theorem closed_stalk_dvr (x : closedPoints (model k N hn)) :
    IsDiscreteValuationRing ((model k N hn).presheaf.stalk x.val) := by
  let a := parameter k N hn
  let h := parameter_transcendental k N hn
  let : IsIntegral (glued k a (parameter_ne_zero k N hn)) := model_integral k N hn
  obtain ⟨p,hp⟩ | ⟨p,hp⟩ := OpenDiagram.twoOpen_range (overlapOpen k a (parameter_ne_zero k N hn))
    (reciprocalOpen k a (parameter_ne_zero k N hn)) x.val
  · let : IsDedekindDomain (normalizedLine k a) := chart_dedekind k N hn a h
    rw [← hp]
    exact stalk_dvr_of_chart (.of (normalizedLine k a)) (chart_not_isField a h)
      (firstOpen k a (parameter_ne_zero k N hn)) p (hp ▸ x.property)
  · have hi : Transcendental k a⁻¹ := fun t ↦ h (IsAlgebraic.inv_iff.mp t)
    let : IsDedekindDomain (normalizedLine k a⁻¹) := chart_dedekind k N hn _ hi
    rw [← hp]
    exact stalk_dvr_of_chart (.of (normalizedLine k a⁻¹)) (chart_not_isField _ hi)
      (secondOpen k a (parameter_ne_zero k N hn)) p (hp ▸ x.property)

theorem finite_complement_affine (R : Type*) [CommRing R] [IsDedekindDomain R]
    (U : Set (PrimeSpectrum R)) (hu : IsOpen U) (ne : U.Nonempty) : Uᶜ.Finite := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨_,⟨a,rfl⟩,ha,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hu
  have a0 : a ≠ 0 := fun e ↦ ha (e ▸ p.asIdeal.zero_mem)
  let pts (w : HeightOneSpectrum R) : PrimeSpectrum R := ⟨w.asIdeal,w.isPrime⟩
  apply ((Ideal.finite_factors (I := Ideal.span {a}) (by simpa using a0)).image pts).subset
  intro q hq
  have hq' : a ∈ q.asIdeal := by
    by_contra h
    exact hq (sub h)
  let w : HeightOneSpectrum R := ⟨q.asIdeal,q.isPrime,
    fun e ↦ a0 (by simpa [e] using hq')⟩
  exact ⟨w,Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hq'),rfl⟩

theorem finite_complement (U : (model k N hn).Opens) [Nonempty U] :
    (U : Set (model k N hn))ᶜ.Finite := by
  let a := parameter k N hn
  let h := parameter_transcendental k N hn
  have inU : genericPoint (model k N hn) ∈ U :=
    ((genericPoint_spec _).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have aux (R : CommRingCat) [IsDedekindDomain R] (i : Spec R ⟶ model k N hn) [IsOpenImmersion i] :
      (i ⁻¹' (U : Set _))ᶜ.Finite := by
    apply finite_complement_affine R (i ⁻¹' (U : Set _)) (U.isOpen.preimage i.continuous)
    refine ⟨genericPoint (Spec R),?_⟩
    change i (genericPoint (Spec R)) ∈ U
    rwa [genericPoint_eq_of_isOpenImmersion i]
  let i := firstOpen k a (parameter_ne_zero k N hn)
  let j := secondOpen k a (parameter_ne_zero k N hn)
  let hi : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (firstOpen k a (parameter_ne_zero k N hn)))
  let hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (secondOpen k a (parameter_ne_zero k N hn)))
  let : IsDedekindDomain (normalizedLine k a) := chart_dedekind k N hn a h
  let : IsDedekindDomain (normalizedLine k a⁻¹) := chart_dedekind k N hn _ fun t ↦ h (IsAlgebraic.inv_iff.mp t)
  apply (((@aux (.of (normalizedLine k a)) (chart_dedekind k N hn a h) i hi).image i).union
    ((@aux (.of (normalizedLine k a⁻¹)) (chart_dedekind k N hn _ fun t ↦ h (IsAlgebraic.inv_iff.mp t)) j hj).image j)).subset
  intro y hy
  obtain ⟨x,rfl⟩ | ⟨x,rfl⟩ := OpenDiagram.twoOpen_range (overlapOpen k a (parameter_ne_zero k N hn)) (reciprocalOpen k a (parameter_ne_zero k N hn)) y
  · exact Or.inl ⟨x,hy,rfl⟩
  · exact Or.inr ⟨x,hy,rfl⟩

/-- Intrinsic order of a rational function computed in the DVR stalk of a
closed point. -/
def orderAt (x : closedPoints (model k N hn)) (u : (model k N hn).functionField) : ℤ :=
  letI := closed_stalk_dvr k N hn x
  WithZero.log (Ring.ordFrac ((model k N hn).presheaf.stalk x.val) u)

theorem finite_orders (u : (model k N hn).functionField) (hu : u ≠ 0) :
    (Function.support fun x ↦ orderAt k N hn x u).Finite := by
  obtain ⟨U,_,a,ne,ha,unit⟩ := exists_isUnit_germ_eq (model k N hn) u hu
  apply ((finite_complement k N hn U).preimage Subtype.val_injective.injOn).subset
  intro x hx
  by_contra hU
  apply hx
  have h : x.val ∈ U := by simpa using hU
  let := closed_stalk_dvr k N hn x
  change WithZero.log (Ring.ordFrac ((model k N hn).presheaf.stalk x.val) u) = 0
  rw [← ha,← Scheme.algebraMap_germ_eq_germToFunctionField (model k N hn) h a,
    Ring.ordFrac_of_isUnit (K := (model k N hn).functionField) (unit.map ((model k N hn).presheaf.germ U x.val h).hom)]
  exact WithZero.log_one

/-- The principal Weil divisor computed at every intrinsic closed point of
the compact scheme. -/
def principal : Additive ((model k N hn).functionField)ˣ →+ Weil (model k N hn) where
  toFun u := Finsupp.ofSupportFinite (fun x ↦ orderAt k N hn x u.toMul.val)
    (finite_orders k N hn _ u.toMul.ne_zero)
  map_zero' := by
    ext x
    let := closed_stalk_dvr k N hn x
    change WithZero.log (Ring.ordFrac _ (1 : (model k N hn).functionField)) = 0
    rw [map_one,WithZero.log_one]
  map_add' u v := by
    ext x
    let := closed_stalk_dvr k N hn x
    change WithZero.log (Ring.ordFrac _ (u.toMul.val * v.toMul.val)) =
      WithZero.log (Ring.ordFrac _ u.toMul.val) + WithZero.log (Ring.ordFrac _ v.toMul.val)
    rw [map_mul,WithZero.log_mul (by simp) (by simp)]

end OggCES.J0.CompactWeil
