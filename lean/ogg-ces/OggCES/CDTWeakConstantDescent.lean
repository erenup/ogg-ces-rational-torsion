import OggCES.CDTPrincipalRationalDescent
import OggCES.CDTWeakFieldParameter
import OggCES.CDTMarkedTwoRational
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Descent from algebraic constants for fields of rational Fourier series.
A finite Galois average projects a finite constant extension onto its
rational-coefficient field. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier Set
open scoped MatrixGroups

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

private abbrev NumberConstants := FiniteGaloisIntermediateField ℚ algebraicConstants

local instance : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
local instance (priority := 2000) (F : NumberConstants) : IsGalois ℚ F.toIntermediateField := F.isGalois

private def constMap (F : NumberConstants) : F →ₐ[ℚ] PuiseuxAmbient :=
  (HahnSeries.C : ℂ →+* PuiseuxAmbient).toRatAlgHom.comp (algebraicConstants.val.comp F.toIntermediateField.val)

private def extendField (K : Subfield PuiseuxAmbient) (F : NumberConstants) :
    IntermediateField K PuiseuxAmbient := IntermediateField.adjoin K (range (constMap F))

private theorem extend_mono (K : Subfield PuiseuxAmbient) :
    Monotone (fun F : NumberConstants ↦ (extendField K F).toSubfield) := by
  intro F E h x hx
  apply IntermediateField.adjoin.mono _ _ _ _ hx
  rintro t ⟨c,rfl⟩
  exact ⟨⟨c.val,h c.property⟩,rfl⟩

private theorem finite_constants {K : Subfield PuiseuxAmbient} {x : PuiseuxAmbient}
    (mem : x ∈ Subfield.closure (algebraicConstantSeries ∪ (K : Set PuiseuxAmbient))) :
    ∃ F : NumberConstants, x ∈ extendField K F := by
  let H := fun F : NumberConstants ↦ (extendField K F).toSubfield
  apply (Subfield.mem_iSup_of_directed (S := H) (extend_mono K).directed_le).mp
  apply (show Subfield.closure _ ≤ iSup H from Subfield.closure_le.mpr ?_) mem
  rintro y (⟨c,rfl⟩|hy)
  · let F := FiniteGaloisIntermediateField.adjoin ℚ {c}
    have h : c ∈ F.toIntermediateField := FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp (le_refl F)
    exact le_iSup H F (IntermediateField.subset_adjoin K (range (constMap F)) ⟨⟨c,h⟩,rfl⟩)
  · apply le_iSup H ⊥
    exact (extendField K ⊥).algebraMap_mem ⟨y,hy⟩

/-- Taking the coefficient-wise rational elements reverses extension of
algebraic constants for every subfield of rational Fourier series. -/
theorem rational_constant_descent {K : Subfield PuiseuxAmbient} (rational : K ≤ rationalCoefficients)
    {x : PuiseuxAmbient} (fixed : x ∈ rationalCoefficients)
    (mem : x ∈ Subfield.closure (algebraicConstantSeries ∪ (K : Set PuiseuxAmbient))) : x ∈ K := by
  classical
  obtain ⟨F,hx⟩ := finite_constants mem
  let G := F ≃ₐ[ℚ] F
  let σ (s : G) := (complexLift (s.liftNormal algebraicConstants)).toRingEquiv
  let act (s : G) := coefficientEquiv (σ s)
  have fixes (s : G) {a : PuiseuxAmbient} (ha : a ∈ rationalCoefficients) : act s a = a :=
    Subfield.mem_iInf.mp ha (σ s)
  have conjugate (s : G) (z : F) : act s (constMap F z) = constMap F (s z) := by
    change (HahnSeries.C _ : PuiseuxAmbient).map (σ s).toRingHom = HahnSeries.C _
    rw [HahnSeries.map_C]
    apply congrArg HahnSeries.C
    exact (complexLift_agrees _ _).trans (congrArg Subtype.val (s.liftNormal_commutes algebraicConstants z))
  let S := range (constMap F)
  have alg (z) (hz : z ∈ S) : IsAlgebraic K z := by
    obtain ⟨c,rfl⟩ := hz
    exact ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) c).algHom (constMap F)).extendScalars
      (algebraMap ℚ K).injective
  have mulclosed : ↑(Submonoid.closure S) ⊆ (Submodule.span K S : Set PuiseuxAmbient) := by
    intro y hy
    apply Submodule.subset_span
    have sub : Submonoid.closure S ≤ MonoidHom.mrange (constMap F) :=
      Submonoid.closure_le.mpr (fun _ z ↦ z)
    exact sub hy
  have span : x ∈ Submodule.span K S := by
    change x ∈ (IntermediateField.adjoin K S).toSubalgebra.toSubmodule at hx
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg,Algebra.adjoin_eq_span_of_subset K mulclosed] at hx
    exact hx
  have tr (y) (hy : y ∈ Submodule.span K S) : (∑ s : G, act s y) ∈ K := by
    induction hy using Submodule.span_induction with
    | mem z h =>
      obtain ⟨c,rfl⟩ := h
      have e : (∑ s : G, act s (constMap F c)) = (Algebra.trace ℚ F c : PuiseuxAmbient) := calc
        _ = constMap F (∑ s : F ≃ₐ[ℚ] F, s c) := by rw [map_sum]; exact Finset.sum_congr rfl (fun s _ ↦ conjugate s c)
        _ = _ := by rw [← trace_eq_sum_automorphisms,(constMap F).commutes]; rfl
      rw [e]; exact SubfieldClass.ratCast_mem K _
    | zero => simp
    | add y z _ _ hy hz =>
      simpa only [map_add,Finset.sum_add_distrib] using K.add_mem hy hz
    | smul a z _ hz =>
      change (∑ s : G, act s ((a:PuiseuxAmbient)*z)) ∈ K
      simpa only [map_mul,fun s ↦ fixes s (rational a.property),← Finset.mul_sum] using K.mul_mem a.property hz
  have sum := tr x span
  have eqn : (∑ s : G, act s x) = Fintype.card G * x := by simp [fun s ↦ fixes s fixed,nsmul_eq_mul]
  rw [eqn] at sum
  have nc : (Fintype.card G : PuiseuxAmbient) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [nc] using K.div_mem sum (show (Fintype.card G : PuiseuxAmbient) ∈ K by simp)

theorem integral_series_rational {h : ℕ} (hh : 0<h) (A : PowerSeries ℤ) :
    seriesEmbedding hh A ∈ rationalCoefficients := by
  apply Subfield.mem_iInf.mpr
  intro σ
  change coefficientEquiv σ (seriesAt hh (A.map (Int.castRingHom ℂ))) = _
  apply HahnSeries.ext
  funext a
  change σ ((seriesAt hh (A.map (Int.castRingHom ℂ))).coeff a) = (seriesAt hh (A.map (Int.castRingHom ℂ))).coeff a
  by_cases ha : ∃ n : ℕ, (n:ℚ)/h = a
  · obtain ⟨n,rfl⟩ := ha
    simp only [series_coeff,PowerSeries.coeff_map,Int.coe_castRingHom,map_intCast]
  · have no : ∀ n : ℕ, (n:ℚ)/h ≠ a := by simpa using ha
    rw [series_coeff_zero hh _ _ no,map_zero]

theorem weak_rational (N : ℕ) : (R N).toSubfield ≤ rationalCoefficients := by
  let h : base ≤ rationalCoefficients := (lambda_in_congruence N).trans inf_le_right
  suffices R N ≤ Subfield.extendScalars h from this
  unfold R
  split
  · exact bot_le
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨_,_,_,_,_,_,_,w,d,b,S,_,_,rfl⟩
    have q := integral_series_rational w.property (PowerSeries.X : PowerSeries ℤ)
    change seriesAt w.property (PowerSeries.map _ PowerSeries.X) ∈ rationalCoefficients at q
    rw [PowerSeries.map_X] at q
    exact rationalCoefficients.div_mem (rationalCoefficients.mul_mem (rationalCoefficients.zpow_mem q b)
      (integral_series_rational w.property S)) (by simp)

/-- Checking the inclusion M(2N) ⊆ R(2N) after adjoining the algebraic
constants is equivalent to checking it in the original rational fields. -/
theorem principal_le_iff_after_constants {N : ℕ} (hn : 0<N) :
    M N ≤ R N ↔ principalAmbient ⟨2*N,by positivity⟩ ≤
      Subfield.closure (algebraicConstantSeries ∪ ((R N).toSubfield : Set PuiseuxAmbient)) := by
  constructor
  · intro incl
    rw [principal_rational_descent hn]
    exact Subfield.closure_mono (Set.union_subset_union_right _ incl)
  · intro upper x hx
    rw [M,if_neg hn.ne'] at hx
    exact rational_constant_descent (weak_rational N) hx.2 (upper hx.1)

end OggCES.CDT.WeakFields
