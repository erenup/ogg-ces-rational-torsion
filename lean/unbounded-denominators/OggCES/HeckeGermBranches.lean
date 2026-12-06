module

public import OggCES.ComplexFourierGerms
public import OggCES.AffineHecke
public import OggCES.GoodHeckeCosets

/-! Conjugate embeddings of the actual Fourier fields into one fixed
meromorphic germ field, obtained by the analytic modular transformations. -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 180000

namespace OggCES.J0.HeckeBranches

open Function Filter UpperHalfPlane Polynomial ComplexFourier FourierBaseChange
open scoped MatrixGroups Topology Manifold Polynomial

attribute [local instance] FourierBaseChange.planeAlgebra GlobalTate.polyAlg

variable {N : ℕ} (hn : 0 < N) (z : ℍ) (g : SL(2,ℤ))

theorem analytic_unique {f k : ℍ → ℂ} (hf : MDiff f) (hk : MDiff k)
    (eqn : (f ∘ ofComplex) =ᶠ[𝓝[≠] (z : ℂ)] (k ∘ ofComplex)) : f = k := by
  have hol := (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  have hol' := (UpperHalfPlane.mdifferentiable_iff.mp hk).analyticOnNhd isOpen_upperHalfPlaneSet
  have e := hol.eqOn_of_preconnected_of_frequently_eq hol' (convex_halfSpace_im_gt 0).isPreconnected z.im_pos eqn.frequently
  funext w
  simpa only [comp_apply,ofComplex_apply] using e w.im_pos

def transform (a : plane ℂ N hn.ne') (w : ℍ) := planeFunction hn a (g • w)

theorem transform_holo (a : plane ℂ N hn.ne') : MDiff (transform hn g a) :=
  (planeFunction_holomorphic hn a).comp (mdifferentiable_smul (g := g) (by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ)
    rw [Matrix.SpecialLinearGroup.det_mapGL]; exact zero_lt_one))

def planeAt : plane ℂ N hn.ne' →+* DiscCenter.germs (z : ℂ) :=
  let f : plane ℂ N hn.ne' →+* (ℂ → ℂ) := RingHom.pi fun x ↦
    (Pi.evalRingHom _ (g • ofComplex x)).comp (planeFunction hn)
  ((Germ.coeRingHom (𝓝[≠] (z:ℂ))).comp f).codRestrict _ fun a ↦
    ⟨_, ((UpperHalfPlane.mdifferentiable_iff.mp (transform_holo hn g a)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt,rfl⟩

theorem planeAt_injective : Injective (planeAt hn z g) := by
  intro a b eq
  have e := analytic_unique z (transform_holo hn g a) (transform_holo hn g b)
    (Germ.coe_eq.mp (congrArg Subtype.val eq))
  apply planeFunction_injective hn
  funext w
  simpa only [transform,smul_inv_smul] using congrFun e (g⁻¹ • w)

def complex : GlobalTate.field ℂ N hn.ne' →+* DiscCenter.germs (z : ℂ) :=
  letI := plane_fractionField ℂ N hn.ne'
  IsFractionRing.lift (planeAt_injective hn z g)

def rational : GlobalTate.field ℚ N hn.ne' →+* DiscCenter.germs (z : ℂ) :=
  (complex hn z g).comp (FourierGalois.rationalInclusion ℂ N hn.ne')


theorem complex_regular (a : plane ℂ N hn.ne') :
    complex hn z g (algebraMap _ _ a) = planeAt hn z g a := by
  let := plane_fractionField ℂ N hn.ne'
  exact IsFractionRing.lift_algebraMap (planeAt_injective hn z g) a

def first : GlobalTate.field ℚ N hn.ne' := GlobalTate.polynomialBase ℚ N hn.ne' X

def second : GlobalTate.field ℚ N hn.ne' :=
  ⟨GlobalTate.jN ℚ N hn.ne',IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem first_germ :
    (rational hn z g (first hn)).val = ((analyticJ ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z : ℂ)) ℂ) := by
  have e : FourierGalois.rationalInclusion ℂ N hn.ne' (first hn) =
      algebraMap (plane ℂ N hn.ne') (GlobalTate.field ℂ N hn.ne') (PlaneNormalization.first ℂ N hn.ne') := by
    apply Subtype.ext
    change coefficients ℂ (GlobalTate.polynomialBase ℚ N hn.ne' X).val = GlobalTate.j ℂ
    rw [GlobalTate.polynomialBase_X,coefficients_asLaurent]
  change (complex hn z g _).val = _
  rw [e,complex_regular]
  have ep : ComplexFourier.polynomial hn (C X) = PlaneNormalization.first ℂ N hn.ne' := by simp [polynomial]
  rw [← ep]
  change ((fun w : ℂ ↦ planeFunction hn (polynomial hn (C X)) (g • ofComplex w)) : Germ (𝓝[≠] (z : ℂ)) ℂ) = _
  rw [planeFunction_polynomial]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z : ℂ)) ℂ))
  funext w
  change ((C X : ℂ[X][X]).map _).eval _ = _
  simp only [Polynomial.map_C,Polynomial.eval_C,coe_evalRingHom,Polynomial.eval_X]
  exact analyticJ_invariant g _

theorem second_germ :
    (rational hn z g (second hn)).val =
      ((fun w : ℂ ↦ analyticJ (dilatePoint N hn (g • ofComplex w))) : Germ (𝓝[≠] (z : ℂ)) ℂ) := by
  have e : FourierGalois.rationalInclusion ℂ N hn.ne' (second hn) =
      algebraMap (plane ℂ N hn.ne') (GlobalTate.field ℂ N hn.ne') (PlaneNormalization.second ℂ N hn.ne') :=
    Subtype.ext (coefficients_asLaurent ℂ _)
  change (complex hn z g _).val = _
  rw [e,complex_regular]
  have ep : polynomial hn X = PlaneNormalization.second ℂ N hn.ne' := by simp [polynomial]
  rw [← ep]
  change ((fun w : ℂ ↦ planeFunction hn (polynomial hn X) (g • ofComplex w)) : Germ (𝓝[≠] (z : ℂ)) ℂ) = _
  rw [planeFunction_polynomial]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z : ℂ)) ℂ))
  funext w
  change ((X : ℂ[X][X]).map _).eval _ = _
  simp

private theorem evaluates_plane (a : plane ℂ N hn.ne') (w : ℍ) :
    LaurentEvaluation.Evaluates a.val (Periodic.qParam 1 w) (planeFunction hn a w) := by
  obtain ⟨P,rfl⟩ := polynomial_surjective hn a
  rw [polynomial_val,planeFunction_polynomial]
  exact LaurentEvaluation.eval_poly hn P w

/-- Identification on every intermediate degeneracy coordinate, even when
that coordinate requires a fraction in the two endpoint generators. -/
theorem intermediate_germ {d : ℕ} (hd : 0 < d) (dvd : d ∣ N) :
    (rational hn z g ⟨GlobalTate.jN ℚ d hd.ne',JFourier.intermediate_j_mem N hn.ne' hd.ne' dvd⟩).val =
      ((fun w : ℂ ↦ analyticJ (dilatePoint d hd (g • ofComplex w))) : Germ (𝓝[≠] (z : ℂ)) ℂ) := by
  let K := GlobalTate.field ℂ N hn.ne'
  let A := plane ℂ N hn.ne'
  let := plane_fractionField ℂ N hn.ne'
  let x : K := FourierGalois.rationalInclusion ℂ N hn.ne' ⟨_,JFourier.intermediate_j_mem N hn.ne' hd.ne' dvd⟩
  obtain ⟨a,b,nb,e⟩ := IsFractionRing.div_surjective A x
  have nz : algebraMap A K b ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp nb)
  have frac := (div_eq_iff nz).mp e
  have l : a.val = GlobalTate.jN ℂ d hd.ne' * b.val := by
    have lx : x.val = GlobalTate.jN ℂ d hd.ne' := coefficients_asLaurent ℂ _
    have eq := congrArg Subtype.val frac
    change a.val = x.val * b.val at eq
    rwa [lx] at eq
  have values (w : ℍ) : planeFunction hn a w = analyticJ (dilatePoint d hd w) * planeFunction hn b w := by
    have ev := evaluates_plane hn a w
    have ev' := LaurentEvaluation.Evaluates.mul (Periodic.qParam_ne_zero _)
      (JFourier.hasSum_laurentSeries d hd w) (evaluates_plane hn b w)
    rw [l] at ev
    exact ev.unique ev'
  let f (w : ℍ) := analyticJ (dilatePoint d hd (g • w))
  have md : MDiff f := (analyticJ_holomorphic.comp (dilate_mdifferentiable d hd)).comp
    (mdifferentiable_smul (g := g) (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ); simp))
  let F := DiscCenter.germOf (z : ℂ) (f ∘ ofComplex)
    (((UpperHalfPlane.mdifferentiable_iff.mp md).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt)
  change (complex hn z g x).val = F.val
  apply congrArg Subtype.val
  rw [← e,map_div₀,complex_regular,complex_regular]
  apply (div_eq_iff ((map_ne_zero_iff _ (planeAt_injective hn z g)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp nb))).mpr
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w ↦ values (g • ofComplex w)

private theorem pair_ext {E D : Type*} [Field E] [Algebra ℚ E] [DivisionRing D]
    (x y : E) (f k : IntermediateField.adjoin ℚ ({x,y} : Set E) →+* D)
    (one : f ⟨x,IntermediateField.subset_adjoin _ _ (by simp)⟩ = k ⟨x,by exact IntermediateField.subset_adjoin _ _ (by simp)⟩)
    (two : f ⟨y,IntermediateField.subset_adjoin _ _ (by simp)⟩ = k ⟨y,by exact IntermediateField.subset_adjoin _ _ (by simp)⟩) :
    f = k := by
  let A := IntermediateField.adjoin ℚ ({x,y} : Set E)
  let i : ℚ →+* A := (algebraMap ℚ E).codRestrict A.toSubfield fun c ↦ A.algebraMap_mem c
  apply RingHom.ext
  rintro ⟨w,hw⟩
  apply IntermediateField.adjoin_induction ℚ (motive := fun u he ↦ f ⟨u,he⟩ = k ⟨u,he⟩)
    _ (fun c ↦ RingHom.congr_fun (Subsingleton.elim (f.comp i) (k.comp i)) c) _ _ _ hw
  · rintro e (rfl | h); exact one
    obtain rfl := Set.mem_singleton_iff.mp h
    exact two
  · intro a b ha hb ea eb
    exact (map_add f ⟨a,ha⟩ ⟨b,hb⟩).trans ((congrArg₂ (· + ·) ea eb).trans (map_add k _ _).symm)
  · intro a ha e
    exact (map_inv₀ f ⟨a,ha⟩).trans ((congrArg (·⁻¹) e).trans (map_inv₀ k _).symm)
  · intro a b ha hb ea eb
    exact (map_mul f ⟨a,ha⟩ ⟨b,hb⟩).trans ((congrArg₂ (· * ·) ea eb).trans (map_mul k _ _).symm)

theorem field_ext {D : Type*} [DivisionRing D] (f k : GlobalTate.field ℚ N hn.ne' →+* D)
    (one : f (first hn) = k (first hn)) (two : f (second hn) = k (second hn)) : f = k := by
  have eq : first hn = ⟨GlobalTate.j ℚ,IntermediateField.subset_adjoin _ _ (by simp)⟩ :=
    Subtype.ext (GlobalTate.polynomialBase_X ℚ N hn.ne')
  rw [eq] at one
  exact pair_ext (GlobalTate.j ℚ) (GlobalTate.jN ℚ N hn.ne') f k one two

theorem level_pos (r : ℕ) [Fact r.Prime] {N : ℕ} (hn : 0 < N) : 0 < r*N := Nat.mul_pos (Fact.out : r.Prime).pos hn

end OggCES.J0.HeckeBranches
