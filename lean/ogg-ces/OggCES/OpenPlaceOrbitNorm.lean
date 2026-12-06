import OggCES.SupportedFiniteCover
import OggCES.DegeneracyPullback
import OggCES.CompactLevelOneGeometry

/-! The product of the distinct modular conjugates of a rational regular
function is a polynomial in j. Its quotient by the original regular
function is regular on the same affine normalization. -/

section
noncomputable section
set_option maxHeartbeats 160000
namespace OggCES.J0.CongruenceFourier.OpenPlace
open Function Polynomial CongruenceSubgroup GlobalTate
open scoped Polynomial MatrixGroups
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower

def orbitRat {N : ℕ} (hn : 0 < N) : IntegralFourier.jField N →+* orbitTower :=
  (tower.subtype.comp ((slashFixed (Gamma0 N)).subtype.comp (rationalFixedEmbedding N))).codRestrict orbitTower fun x ↦
    coreFixed_le_orbit ⟨N,hn⟩ (fun g hg ↦ (rationalFixedEmbedding N x).property g ((Gamma0 N).normalCore_le hg))

def rawField {N : ℕ} (hn : 0 < N) : field ℚ N hn.ne' →+* PuiseuxAmbient :=
  (laurentAt one_pos).comp ((FourierBaseChange.coefficients ℂ).comp (field ℚ N hn.ne').toSubfield.subtype)

private theorem nested_val {X L : Type*} [Field X] [Field L] {T O : Subfield L}
    {S : Subfield T} (i : X →+* S) (mem : ∀ x, (T.subtype.comp (S.subtype.comp i)) x ∈ O)
    (x : X) : (((T.subtype.comp (S.subtype.comp i)).codRestrict O mem) x).val =
      (i x).val.val := rfl

private theorem orbitRat_val {N : ℕ} (hn : 0 < N) (x : IntegralFourier.jField N) :
    (orbitRat hn x).val = (rationalFixedEmbedding N x).val.val :=
  nested_val (T := tower) (O := orbitTower) (rationalFixedEmbedding N) _ x

private theorem inclusion_val {L : Type*} [Field L] {A B : Subfield L} (h : A ≤ B) (x : A) :
    (Subfield.inclusion h x).val = x.val := rfl

private theorem orbitRat_tower {N : ℕ} (hn : 0 < N) (x : IntegralFourier.jField N) :
    orbitIntoTower (orbitRat hn x) = (rationalFixedEmbedding N x).val :=
  Subtype.ext ((inclusion_val orbitTower_le _).trans (orbitRat_val hn x))

private theorem galois_val (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : orbitTower) :
    (orbitGalois σ x).val = coefficientEquiv (complexLift σ).toRingEquiv x.val := rfl

private theorem fixed_coeff (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : orbitTower)
    (fix : orbitGalois σ x = x) :
    coefficientEquiv (complexLift σ).toRingEquiv (orbitIntoTower x).val = (orbitIntoTower x).val := by
  rw [inclusion_val orbitTower_le, ← galois_val]
  exact congrArg Subtype.val fix

private theorem raw_val {N : ℕ} (hn : 0 < N) (x : field ℚ N hn.ne') :
    rawField hn x = laurentAt one_pos (FourierBaseChange.coefficients ℂ x.val) := rfl

private theorem fourier_val {N : ℕ} (hn : N ≠ 0) (v : IntegralFourier.jField N) :
    (Degeneracy.fourierEquiv hn v).val = JFourier.asLaurent ℚ v.val := by
  rfl

theorem rawField_fourier {N : ℕ} (hn : 0 < N) (v : IntegralFourier.jField N) :
    rawField hn (Degeneracy.fourierEquiv hn.ne' v) = (orbitRat hn v).val := by
  rw [raw_val, fourier_val, orbitRat_val, rationalFixedEmbedding_val,
    FourierBaseChange.coefficients_asLaurent]

def fieldInto {N : ℕ} (hn : 0 < N) : field ℚ N hn.ne' →+* orbitTower :=
  (rawField hn).codRestrict orbitTower fun x ↦ by
    obtain ⟨v,rfl⟩ := (Degeneracy.fourierEquiv hn.ne').surjective x
    rw [rawField_fourier]
    exact (orbitRat hn v).property

theorem fieldInto_fourier {N : ℕ} (hn : 0 < N) (v : IntegralFourier.jField N) :
    fieldInto hn (Degeneracy.fourierEquiv hn.ne' v) = orbitRat hn v := Subtype.ext (rawField_fourier hn v)

theorem fieldInto_val {N : ℕ} (hn : 0 < N) (x : field ℚ N hn.ne') :
    (fieldInto hn x).val = laurentAt one_pos (FourierBaseChange.coefficients ℂ x.val) := rfl

def poly : ℚ[X] →+* orbitTower := (fieldInto one_pos).comp (polynomialBase ℚ 1 one_ne_zero)

local instance : CharZero (LaurentSeries ℚ) :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) HahnSeries.C_injective

private theorem polynomial_laurent {N : ℕ} (hn : 0 < N) :
    (Degeneracy.laurent hn.ne').comp (polynomialBase ℚ N hn.ne') =
      Polynomial.eval₂RingHom (Rat.castHom (LaurentSeries ℚ)) (GlobalTate.j ℚ) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  exact (polynomialBase_X ℚ N hn.ne').trans (Polynomial.eval₂_X _ _).symm

private theorem polynomial_val {N : ℕ} (hn : 0 < N) (p : ℚ[X]) :
    (polynomialBase ℚ N hn.ne' p).val = (polynomialBase ℚ 1 one_ne_zero p).val :=
  RingHom.congr_fun ((polynomial_laurent hn).trans (polynomial_laurent one_pos).symm) p

private theorem poly_val (p : ℚ[X]) :
    (poly p).val = laurentAt one_pos (FourierBaseChange.coefficients ℂ (polynomialBase ℚ 1 one_ne_zero p).val) :=
  fieldInto_val one_pos _

theorem fieldInto_poly {N : ℕ} (hn : 0 < N) (p : ℚ[X]) : fieldInto hn (polynomialBase ℚ N hn.ne' p) = poly p :=
  Subtype.ext ((fieldInto_val hn _).trans ((congrArg (fun f : LaurentSeries ℚ ↦ laurentAt one_pos
    (FourierBaseChange.coefficients ℂ f)) (polynomial_val hn p)).trans (poly_val p).symm))

@[instance_reducible] def orbitAlg : Algebra ℚ[X] orbitTower := poly.toAlgebra
attribute [local instance] orbitAlg

def fieldHom {N : ℕ} (hn : 0 < N) : field ℚ N hn.ne' →ₐ[ℚ[X]] orbitTower :=
  { fieldInto hn with commutes' := fieldInto_poly hn }

theorem rat_galois {N : ℕ} (hn : 0 < N) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : IntegralFourier.jField N) :
    orbitGalois σ (orbitRat hn x) = orbitRat hn x :=
  Subtype.ext <| by
    rw [galois_val, orbitRat_val]
    exact ((gammaZero_rational_fixed hn (rationalFixedEmbedding N x).val).2 ⟨x,rfl⟩).2 σ

private theorem geo_poly (g : SL(2,ℤ)) (p : ℚ[X]) : orbitGeometric g (poly p) = poly p := by
  apply orbitIntoTower.injective
  rw [orbitGeometric_inclusion]
  let v := (Degeneracy.fourierEquiv one_ne_zero).symm (polynomialBase ℚ 1 one_ne_zero p)
  have q : poly p = orbitRat one_pos v := by
    rw [← fieldInto_fourier]
    exact congrArg (fieldInto one_pos) ((Degeneracy.fourierEquiv one_ne_zero).apply_symm_apply _).symm
  rw [q, orbitRat_tower]
  exact (rationalFixedEmbedding 1 v).property g⁻¹ (Gamma0_mem.mpr (Subsingleton.elim _ _))

private theorem arith_poly (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (p : ℚ[X]) :
    orbitGalois σ (poly p) = poly p := by
  change orbitGalois σ (fieldInto one_pos _) = _
  obtain ⟨v,hv⟩ := (Degeneracy.fourierEquiv one_ne_zero).surjective (polynomialBase ℚ 1 one_ne_zero p)
  change orbitGalois σ (fieldInto one_pos (polynomialBase ℚ 1 one_ne_zero p)) = fieldInto one_pos _
  rw [← hv,fieldInto_fourier]
  exact rat_galois one_pos σ v

def conjugates (x : orbitTower) : Finset orbitTower := (jointOrbit_finite x).toFinset

theorem mem_conjugates {v x : orbitTower} : v ∈ conjugates x ↔ v ∈ jointOrbit x := Set.Finite.mem_toFinset _

private theorem prod_invariant {F : Type*} [Field F] (e : F ≃+* F) (s : Finset F)
    (pres : ∀ x ∈ s, e x ∈ s) : e (∏ x ∈ s, x) = ∏ x ∈ s, x := by
  classical
  rw [map_prod]
  apply Finset.prod_nbij' e e.symm
  · exact pres
  · have img : s.image e = s := Finset.eq_of_subset_of_card_le
      (by rintro _ h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h; exact pres x hx)
      (by rw [Finset.card_image_of_injective _ e.injective])
    intro x hx
    have hi := Finset.mem_image.mp (show x ∈ s.image e from img.symm ▸ hx)
    obtain ⟨a,ha,rfl⟩ := hi
    simpa using ha
  · simp
  · simp
  · simp

def product (x : orbitTower) := ∏ y ∈ conjugates x, y

theorem product_rational (x : orbitTower) :
    ∃ k : field ℚ 1 one_ne_zero, fieldInto one_pos k = product x := by
  have G (g : SL(2,ℤ)) : orbitGeometric g (product x) = product x :=
    prod_invariant _ _ (fun _ h ↦ mem_conjugates.mpr (slash_mem_jointOrbit (mem_conjugates.mp h) g⁻¹))
  have A (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : orbitGalois σ (product x) = product x :=
    prod_invariant _ _ (fun _ h ↦ mem_conjugates.mpr (galois_mem_jointOrbit (mem_conjugates.mp h) σ))
  obtain ⟨v,e⟩ := (gammaZero_rational_fixed one_pos (orbitIntoTower (product x))).1 ⟨fun g _ ↦ by
    have eqn := congrArg orbitIntoTower (G g⁻¹)
    rw [orbitGeometric_inclusion] at eqn
    simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using eqn,
    fun σ ↦ fixed_coeff σ _ (A σ)⟩
  refine ⟨(Degeneracy.fourierEquiv one_ne_zero) v,?_⟩
  rw [fieldInto_fourier]
  exact orbitIntoTower.injective ((orbitRat_tower one_pos v).trans e)

theorem integral_conjugate {x v : orbitTower} (hx : IsIntegral ℚ[X] x) (hv : v ∈ jointOrbit x) :
    IsIntegral ℚ[X] v := by
  obtain ⟨σ,g,rfl⟩ := hv
  let a : orbitTower →ₐ[ℚ[X]] orbitTower := {(orbitGalois σ).toRingHom with commutes' := arith_poly σ}
  let b : orbitTower →ₐ[ℚ[X]] orbitTower := {(orbitGeometric g⁻¹).toRingHom with commutes' := geo_poly g⁻¹}
  have h := (hx.map a).map b
  change IsIntegral ℚ[X] (orbitRightSlash (g⁻¹)⁻¹ (orbitGalois σ x)) at h
  simpa only [inv_inv] using h

theorem product_polynomial {x : orbitTower} (hx : IsIntegral ℚ[X] x) :
    ∃ p : ℚ[X], poly p = product x := by
  obtain ⟨z,e⟩ := product_rational x
  have integral : IsIntegral ℚ[X] (product x) :=
    (integralClosure ℚ[X] orbitTower).prod_mem fun y hy ↦ integral_conjugate hx (mem_conjugates.mp hy)
  have hz := (isIntegral_algHom_iff (fieldHom one_pos) (fieldHom one_pos).injective).1
    (show IsIntegral ℚ[X] (fieldHom one_pos z) from e ▸ integral)
  obtain ⟨p,hp⟩ := CompactLevelOne.finite_polynomial_surjective ℚ (⟨z,hz⟩ : affineRing ℚ 1 one_ne_zero)
  refine ⟨p,(fieldInto_poly one_pos p).symm.trans ((congrArg (fieldInto one_pos) (congrArg Subtype.val hp)).trans e)⟩

theorem product_quotient_integral {x : orbitTower} (nz : x ≠ 0) (hx : IsIntegral ℚ[X] x) :
    IsIntegral ℚ[X] (product x / x) := by
  classical
  have mem := mem_conjugates.mpr (self_mem_jointOrbit x)
  have eqn : product x / x = ∏ y ∈ (conjugates x).erase x, y := by
    apply (div_eq_iff nz).2
    exact (Finset.prod_erase_mul _ _ mem).symm
  rw [eqn]
  exact (integralClosure ℚ[X] orbitTower).prod_mem fun y hy ↦
    integral_conjugate hx (mem_conjugates.mp (Finset.mem_of_mem_erase hy))

end OggCES.J0.CongruenceFourier.OpenPlace
