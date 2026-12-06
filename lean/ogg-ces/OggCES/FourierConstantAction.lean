import OggCES.FourierGalois

/-! Adjoining the algebraic constants to the rational level field gives
the full absolute Galois action on its Fourier coefficients. -/

section
noncomputable section

namespace OggCES.J0.FourierGalois
open FourierBaseChange JFourier IntermediateField

variable (N : ℕ) (hN : N ≠ 0)


local instance base : Algebra (generatedField ℚ N hN) (generatedField Constants N hN) := (rationalInclusion Constants N hN).toAlgebra

theorem arithmetic_mem (σ : Gal(Constants/ℚ)) {x : LaurentSeries Constants}
    (mem : x ∈ generatedField Constants N hN) : act Constants σ.toRingEquiv x ∈ generatedField Constants N hN := by
  induction mem using IntermediateField.adjoin_induction with
  | mem a ha =>
    have fixes (f : IntegralFourier.K) : act Constants σ.toRingEquiv (asLaurent Constants f) = asLaurent Constants f := by
      rw [← coefficients_asLaurent Constants f,act_rational]
    rcases ha with rfl | hy
    · rw [fixes]; exact subset_adjoin _ _ (by simp)
    · obtain rfl : a = _ := hy
      rw [fixes]; exact subset_adjoin _ _ (by simp)
  | algebraMap c => rw [act_constant]; exact (generatedField Constants N hN).algebraMap_mem _
  | add a b _ _ ha hb => rw [map_add]; exact (generatedField Constants N hN).add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact (generatedField Constants N hN).mul_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact (generatedField Constants N hN).inv_mem ha

/-- Lift an absolute Galois element to the geometric level field by acting
on the coefficients of its actual Laurent expansions. -/
def liftConstant (σ : Gal(Constants/ℚ)) :
    letI := (rationalInclusion Constants N hN).toAlgebra
    Gal(generatedField Constants N hN / generatedField ℚ N hN) := by
  let := (rationalInclusion Constants N hN).toAlgebra
  refine AlgEquiv.ofRingEquiv (f := {
    toFun x := ⟨act Constants σ.toRingEquiv x.val,arithmetic_mem N hN σ x.property⟩
    invFun x := ⟨act Constants σ.symm.toRingEquiv x.val,arithmetic_mem N hN σ.symm x.property⟩
    left_inv x := Subtype.ext (HahnSeries.ext (funext (fun i ↦ σ.symm_apply_apply (x.val.coeff i))))
    right_inv x := Subtype.ext (HahnSeries.ext (funext (fun i ↦ σ.apply_symm_apply (x.val.coeff i))))
    map_add' x y := Subtype.ext (map_add (act Constants σ.toRingEquiv) _ _)
    map_mul' x y := Subtype.ext (map_mul (act Constants σ.toRingEquiv) _ _)
    }) (fun a ↦ Subtype.ext (act_rational Constants σ.toRingEquiv a.val))

@[simp] theorem liftConstant_coeff (σ : Gal(Constants/ℚ)) (x : generatedField Constants N hN) (i : ℤ) :
    ((liftConstant N hN σ x).val.coeff i) = σ (x.val.coeff i) := rfl

/-- The two Galois groups are isomorphic; no compatible automorphism is
an input. Multiplication on both sides is composition. -/
def constantGroupEquiv :
    letI := (rationalInclusion Constants N hN).toAlgebra
    Gal(Constants/ℚ) ≃* Gal(generatedField Constants N hN / generatedField ℚ N hN) := by
  let F : Gal(Constants/ℚ) →* Gal(generatedField Constants N hN / generatedField ℚ N hN) :=
    { toFun := liftConstant N hN
      map_one' := AlgEquiv.ext fun x ↦ Subtype.ext (HahnSeries.ext (funext fun _ ↦ rfl))
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun x ↦ Subtype.ext (HahnSeries.ext (funext fun _ ↦ rfl)) }
  apply MulEquiv.ofBijective F
  constructor
  · intro s t eqn
    ext a
    let x := algebraMap Constants (generatedField Constants N hN) a
    have e := congrArg (fun g : Gal(generatedField Constants N hN / generatedField ℚ N hN) ↦ (g x).val.coeff 0) eqn
    change s ((algebraMap Constants (LaurentSeries Constants) a).coeff 0) =
      t ((algebraMap Constants (LaurentSeries Constants) a).coeff 0) at e
    simpa [LaurentSeries.algebraMap_apply,HahnSeries.C_apply] using e
  · intro g
    obtain ⟨s,_,hs⟩ := coefficients_of_automorphism N hN g
    exact ⟨s,AlgEquiv.ext fun x ↦ Subtype.ext (HahnSeries.ext (funext fun i ↦ (hs x i).symm))⟩

end OggCES.J0.FourierGalois
