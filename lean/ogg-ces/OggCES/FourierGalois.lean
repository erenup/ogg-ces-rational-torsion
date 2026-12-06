import OggCES.FourierTensorBaseChange
import Mathlib.FieldTheory.Normal.Basic

/-! The arithmetic action on the rational and geometric level-N Fourier
fields. An automorphism over the rational Fourier field acts on every
Laurent coefficient through its restriction to the algebraic constants. -/

section
noncomputable section

namespace OggCES.J0.FourierGalois

open JFourier FourierBaseChange IntermediateField
open scoped Polynomial

variable (L : Type*) [Field L] [CharZero L]

/-- Coefficient action on the entire Laurent field. -/
def act (s : L ≃+* L) : LaurentSeries L →+* LaurentSeries L where
  toFun x := x.map s.toRingHom
  map_one' := HahnSeries.map_one s.toRingHom.toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero s.toRingHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add s.toRingHom.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul s.toRingHom.toNonUnitalRingHom

omit [CharZero L] in
theorem act_constant (s : L ≃+* L) (a : L) :
    act L s (algebraMap L (LaurentSeries L) a) = algebraMap L (LaurentSeries L) (s a) := by
  rw [LaurentSeries.algebraMap_apply,LaurentSeries.algebraMap_apply]
  exact HahnSeries.map_single (Γ := ℤ) (a := 0) (r := a) s.toRingHom.toZeroHom

theorem act_rational (s : L ≃+* L) (x : LaurentSeries ℚ) :
    act L s (coefficients L x) = coefficients L x := by
  ext n
  change s (x.coeff n : L) = _
  simp

theorem rational_constant (c : ℚ) : coefficients L (algebraMap ℚ (LaurentSeries ℚ) c) =
    algebraMap L (LaurentSeries L) (c : L) :=
  DFunLike.congr_fun (Subsingleton.elim
    ((coefficients L).comp (algebraMap ℚ (LaurentSeries ℚ)))
    ((algebraMap L (LaurentSeries L)).comp (Rat.castHom L))) c

theorem rational_image (N : ℕ) (hN : N ≠ 0) :
    (generatedField ℚ N hN).toSubfield ≤ (generatedField L N hN).toSubfield.comap (coefficients L) := by
  rw [generatedField, adjoin_toSubfield,Subfield.closure_le]
  rintro z (⟨c,rfl⟩ | rfl | h)
  · change coefficients L _ ∈ generatedField L N hN
    rw [rational_constant]
    exact (generatedField L N hN).algebraMap_mem _
  · change coefficients L _ ∈ generatedField L N hN
    rw [coefficients_asLaurent]
    exact subset_adjoin _ _ (by simp)
  · obtain rfl : z = _ := h
    change coefficients L _ ∈ generatedField L N hN
    rw [coefficients_asLaurent]
    exact subset_adjoin _ _ (by simp)

def rationalInclusion (N : ℕ) (hN : N ≠ 0) : generatedField ℚ N hN →+* generatedField L N hN :=
  ((coefficients L).comp (generatedField ℚ N hN).subtype).codRestrict _
    (fun x ↦ rational_image L N hN x.property)

variable (N : ℕ) (hN : N ≠ 0)

private theorem gen_mem (f : IntegralFourier.K)
    (hf : f ∈ ({IntegralFourier.j,IntegralFourier.substitute N hN IntegralFourier.j} : Set IntegralFourier.K)) :
    asLaurent L f ∈ generatedField L N hN := by
  apply subset_adjoin
  rcases hf with rfl | h
  · exact Set.mem_insert _ _
  · exact Or.inr (congrArg (asLaurent L) h)

/-- Rational functions and constants together generate the whole geometric field. -/
theorem constants_generate :
    Subfield.closure (Set.range (rationalInclusion L N hN) ∪
      Set.range (algebraMap L (generatedField L N hN))) = ⊤ := by
  let E := generatedField L N hN
  let U := Subfield.closure (Set.range (rationalInclusion L N hN) ∪ Set.range (algebraMap L E))
  have sub : E.toSubfield ≤ U.map E.subtype := by
    change (adjoin L _).toSubfield ≤ _
    rw [adjoin_toSubfield,Subfield.closure_le]
    have gen (f : IntegralFourier.K)
        (hf : f ∈ ({IntegralFourier.j,IntegralFourier.substitute N hN IntegralFourier.j} : Set _)) :
        asLaurent L f ∈ U.map E.subtype := by
      let a : generatedField ℚ N hN := ⟨_,gen_mem ℚ N hN f hf⟩
      exact ⟨rationalInclusion L N hN a, Subfield.subset_closure (Or.inl ⟨a,rfl⟩),
        coefficients_asLaurent L f⟩
    rintro z (⟨c,rfl⟩ | rfl | h)
    · exact ⟨algebraMap L E c, Subfield.subset_closure (Or.inr ⟨c,rfl⟩), rfl⟩
    · exact gen _ (by simp)
    · obtain rfl : z = _ := h
      exact gen _ (by simp)
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := sub x.property
  have same : y = x := Subtype.ext e
  exact same ▸ hy

abbrev Constants := AlgebraicClosure ℚ

local instance : IsAlgClosure ℚ Constants :=
  ⟨AlgebraicClosure.isAlgClosed _, AlgebraicClosure.isAlgebraic _⟩

local instance : Normal ℚ Constants := IsAlgClosure.normal _ _
local instance : Algebra.IsAlgebraic ℚ Constants := AlgebraicClosure.isAlgebraic _

/-- Exact coefficient formula for every automorphism over ℚ(j,j_N). -/
theorem coefficients_of_automorphism :
    letI := (rationalInclusion Constants N hN).toAlgebra
    ∀ g : Gal(generatedField Constants N hN / generatedField ℚ N hN),
    ∃ τ : Gal(Constants/ℚ),
      (∀ c, g (algebraMap Constants (generatedField Constants N hN) c) =
        algebraMap Constants (generatedField Constants N hN) (τ c)) ∧
      ∀ x i, ((g x : generatedField Constants N hN) : LaurentSeries Constants).coeff i =
        τ ((x : LaurentSeries Constants).coeff i) := by
  let E := generatedField Constants N hN
  let := (rationalInclusion Constants N hN).toAlgebra
  let : CharZero E := charZero_of_injective_ringHom (f := algebraMap Constants E) (algebraMap Constants E).injective
  let := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := Constants) (A := E) (Subsingleton.elim _ _)
  intro g
  let t := g.toRingEquiv.toRatAlgEquiv.restrictNormal Constants
  have tc (a : Constants) : g (algebraMap Constants E a) = algebraMap Constants E (t a) :=
    (g.toRingEquiv.toRatAlgEquiv.restrictNormal_commutes Constants a).symm
  refine ⟨t,tc,fun x i ↦ ?_⟩
  let f := E.subtype.comp g.toRingEquiv.toRingHom
  let h := (act Constants t.toRingEquiv).comp E.subtype
  have equals : f = h := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top (constants_generate Constants N hN)
    rintro z (⟨r,rfl⟩ | ⟨a,rfl⟩)
    · have fix := g.commutes r
      change E.subtype (g _) = act Constants t.toRingEquiv (coefficients Constants r.val)
      rw [act_rational]
      exact congrArg E.subtype fix
    · change E.subtype (g (algebraMap Constants E a)) = _
      rw [tc]
      exact (act_constant Constants t.toRingEquiv a).symm
  exact congrArg (fun ψ : E →+* LaurentSeries Constants ↦ (ψ x).coeff i) equals

private theorem normal_of_constants (K E C : Type*) [Field K] [Field E] [Field C]
    [Algebra ℚ K] [Algebra ℚ C] [Algebra ℚ E] [Algebra K E] [Algebra C E]
    [IsScalarTower ℚ K E] [IsScalarTower ℚ C E] [IsAlgClosed C] [Algebra.IsAlgebraic ℚ C]
    (gen : adjoin K (Set.range (algebraMap C E)) = ⊤) : Normal K E := by
  have splits (x : E) (hx : x ∈ Set.range (algebraMap C E)) :
      IsIntegral K x ∧ ((minpoly K x).map (algebraMap K E)).Splits := by
    obtain ⟨c,rfl⟩ := hx
    let P := minpoly ℚ c
    let Q := P.map (algebraMap ℚ K)
    have integral := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral
    have monic : Q.Monic := (minpoly.monic integral).map _
    have root : Polynomial.aeval (algebraMap C E c) Q = 0 := by
      rw [Polynomial.aeval_map_algebraMap K,Polynomial.aeval_algebraMap_apply]
      simp [P,minpoly.aeval]
    have hdiv := Polynomial.map_dvd (algebraMap K E) (minpoly.dvd K _ root)
    have splitQ : (Q.map (algebraMap K E)).Splits := by
      rw [show Q.map (algebraMap K E) = (P.map (algebraMap ℚ C)).map (algebraMap C E) by
        dsimp only [Q]
        rw [Polynomial.map_map,Polynomial.map_map,← IsScalarTower.algebraMap_eq ℚ K E,
          ← IsScalarTower.algebraMap_eq ℚ C E]]
      exact (IsAlgClosed.splits _).map _
    exact ⟨⟨Q,monic,root⟩,splitQ.of_dvd (monic.map _).ne_zero hdiv⟩
  have all (x : E) : x ∈ adjoin K (Set.range (algebraMap C E)) := gen ▸ trivial
  let a := isAlgebraic_adjoin (fun x hx ↦ (splits x hx).1)
  refine { toIsAlgebraic := ⟨fun x ↦ ?_⟩, splits' := fun x ↦ splits_of_mem_adjoin K E splits (all x) }
  exact (a.isAlgebraic ⟨x,all x⟩).algHom (adjoin K (Set.range (algebraMap C E))).val

/-- The geometric Fourier field is an actual Galois extension of the rational
Fourier field, obtained by adjoining the algebraic constants. -/
theorem isGalois_constants :
    letI := (rationalInclusion Constants N hN).toAlgebra
    IsGalois (generatedField ℚ N hN) (generatedField Constants N hN) := by
  let K := generatedField ℚ N hN
  let E := generatedField Constants N hN
  let := (rationalInclusion Constants N hN).toAlgebra
  let : CharZero K := charZero_of_injective_ringHom (f := algebraMap ℚ K) (algebraMap ℚ K).injective
  let : CharZero E := charZero_of_injective_ringHom (f := algebraMap Constants E) (algebraMap Constants E).injective
  let := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := K) (A := E) (Subsingleton.elim _ _)
  let := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := Constants) (A := E) (Subsingleton.elim _ _)
  have gen : adjoin K (Set.range (algebraMap Constants E)) = ⊤ := by
    apply IntermediateField.toSubfield_injective
    exact constants_generate Constants N hN
  have := normal_of_constants K E Constants gen
  exact ⟨⟩

end OggCES.J0.FourierGalois
