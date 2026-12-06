import OggCES.BadHeckeProduct
import OggCES.FractionNorm
import OggCES.LocalRoot

/-! The actual field norm over q ↦ qʳ agrees with the integral
Fourier translation norm after p-adic specialization. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open Function PowerSeries HeckeBranches Weierstrass

variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
variable {E : Type*} [Field E] (ι : ℤ_[p] →+* E) (hi : Injective ι)

local notation "hp" => (Fact.out (p := r.Prime))
local notation "T" => FractionRing (PowerSeries E)

def rotation (a : E) (ha : a ≠ 0) : IntegralFourier.K →+* T :=
  (translateFrac ι hi a ha).comp (IntegralFourier.specialize ℤ_[p])

theorem rotation_j {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : rotation ι hi a ha IntegralFourier.j = rotation ι hi b hb IntegralFourier.j) : a = b := by
  let H := PowerSeries.map ι (PowerSeries.map (Int.castRingHom ℤ_[p]) JFourier.unitSeries)
  let l := algebraMap (PowerSeries E) T
  have hz (t : E) (ht : t ≠ 0) : l (C t * X) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mul_ne_zero ((map_ne_zero_iff _ C_injective).mpr ht) X_ne_zero)
  have form (t : E) (ht : t ≠ 0) : rotation ι hi t ht IntegralFourier.j = l (rescale t H) / l (C t * X) := by
    rw [JFourier.integral_fraction]
    simp only [rotation,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,
      translateFrac_algebraMap,map_X,rescale_X]
    rfl
  rw [form,form] at e
  have eq := (div_eq_div_iff (hz a ha) (hz b hb)).mp e
  have power : rescale a H * (C b * X) = rescale b H * (C a * X) :=
    (IsFractionRing.injective _ T) (by simpa only [map_mul] using eq)
  have cancel := mul_right_cancel₀ (X_ne_zero (R:=E)) (by simpa only [mul_assoc] using power :
    (rescale a H * C b) * X = (rescale b H * C a) * X)
  have c := congrArg constantCoeff cancel
  have hc (t : E) : constantCoeff (rescale t H) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul]
    simp only [H,coeff_map,coeff_zero_eq_constantCoeff_apply,JFourier.unitSeries_constant,map_one]
  simpa only [map_mul,hc,one_mul,constantCoeff_C] using c.symm

theorem rotation_dilation (a : E) (ha : a ≠ 0) (root : a^r = 1) (x : IntegralFourier.K) :
    rotation ι hi a ha (IntegralFourier.substitute r (hp).ne_zero x) =
      translateFrac ι hi 1 one_ne_zero (expandFrac p r (hp).ne_zero (IntegralFourier.specialize ℤ_[p] x)) := by
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) x
  simp only [rotation,RingHom.comp_apply,map_div₀,IntegralFourier.substitute_series,
    IntegralFourier.specialize_series,translateFrac_algebraMap,expandFrac_algebraMap,map_expand,
    LocalRoot.rescale_expand _ _ _ root,rescale_one,RingHom.id_apply]

variable {N : ℕ} (hn : 0 < N)

local notation "hb" => (level_pos r hn)
local notation "A" => GlobalTate.field ℚ N hn.ne'
local notation "B" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

def sourceMap : A →+* IntegralFourier.K :=
  (IntegralFourier.jField N).subtype.comp (Degeneracy.fourierEquiv hn.ne').symm.toRingHom

theorem source_fourier (x : IntegralFourier.jField N) :
    sourceMap hn (Degeneracy.fourierEquiv hn.ne' x) = x.val :=
  congrArg Subtype.val ((Degeneracy.fourierEquiv hn.ne').symm_apply_apply x)

def seriesBranch {ζ : E} (hz : IsPrimitiveRoot ζ r) (j : Fin r) : B →+* T :=
  (rotation ι hi (ζ^j.val) (pow_ne_zero _ (hz.isUnit (hp).ne_zero).ne_zero)).comp (sourceMap hb)

theorem seriesBranch_injective {ζ : E} (hz : IsPrimitiveRoot ζ r) : Injective (seriesBranch ι hi hn hz) := by
  intro i j eq
  let jj : IntegralFourier.jField (r*N) := ⟨IntegralFourier.j,by
    simpa only [IntegralFourier.substitute_one] using IntegralFourier.jField_generator (N:=r*N) one_ne_zero (one_dvd _)⟩
  have e := RingHom.congr_fun eq (Degeneracy.fourierEquiv (hb).ne' jj)
  simp only [seriesBranch,RingHom.comp_apply,source_fourier] at e
  exact Fin.ext (hz.pow_inj i.isLt j.isLt (rotation_j ι hi _ _ e))

theorem restrict_series {ζ : E} (hz : IsPrimitiveRoot ζ r) (j : Fin r) :
    (seriesBranch ι hi hn hz j).comp (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))) =
      (translateFrac ι hi 1 one_ne_zero).comp ((expandFrac p r (hp).ne_zero).comp
        ((IntegralFourier.specialize ℤ_[p]).comp (sourceMap hn))) := by
  apply RingHom.ext
  intro x
  obtain ⟨u,rfl⟩ := (Degeneracy.fourierEquiv hn.ne').surjective x
  have de : Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))
      (Degeneracy.fourierEquiv hn.ne' u) =
        Degeneracy.fourierEquiv (hb).ne' (IntegralFourier.degeneracy (hp).ne_zero (dvd_refl (r*N)) u) :=
    Degeneracy.inclusion_function _ _ _ _ u
  simp only [seriesBranch,RingHom.comp_apply,de,source_fourier]
  exact rotation_dilation ι hi _ _ (by rw [pow_right_comm,hz.pow_eq_one,one_pow]) _

private theorem included_val {K : Type*} [Field K] {S U : Subfield K}
    (h : S ≤ U) (x : S) : (Subfield.inclusion h x).val = x.val := rfl

private theorem forgetful_source (u : IntegralFourier.jField N) :
    sourceMap hb (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)
      (FourierDivisor.function hn.ne' u)) = u.val := by
  rw [Forgetful.inclusion_function]
  let h := IntegralFourier.jField_mono (dvd_mul_left N r)
  exact (source_fourier hb (Subfield.inclusion h u)).trans
    (included_val (S := IntegralFourier.jField N) (U := IntegralFourier.jField (r*N)) h u)

private theorem padic_fourier_val (u : IntegralFourier.Functions N) :
    ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul.val =
      IntegralFourier.specialize ℤ_[p] u.toMul.val.val := rfl

private theorem fourier_onFunctions_val (u : IntegralFourier.Functions N) :
    letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    (onFunctions (r:=r) hn u).toMul.val.val =
      sourceMap hn (Algebra.norm A (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)
        (FourierDivisor.function hn.ne' u.toMul.val))) := rfl

private theorem series_norm_product [NeZero N] (bad : r ∣ N) {ζ : E} (hζ : IsPrimitiveRoot ζ r)
    (y : B) :
    letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    translateFrac ι hi 1 one_ne_zero
      (expandFrac p r (hp).ne_zero (IntegralFourier.specialize ℤ_[p] (sourceMap hn (Algebra.norm A y)))) =
        ∏ j : Fin r, seriesBranch ι hi hn hζ j y := by
  let D := Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))
  let := D.toAlgebra
  let : FiniteDimensional A B := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).1
  let : Algebra.IsSeparable A B := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).2
  let base := (translateFrac ι hi 1 one_ne_zero).comp ((expandFrac p r (hp).ne_zero).comp
    ((IntegralFourier.specialize ℤ_[p]).comp (sourceMap hn)))
  have sz : Fintype.card (Fin r) = Module.finrank A B :=
    (Fintype.card_fin r).trans (divided_degree hn bad).symm
  exact norm_product (K:=A) (L:=B) base (seriesBranch ι hi hn hζ)
    (restrict_series ι hi hn hζ) (seriesBranch_injective ι hi hn hζ) sz y

private theorem fourier_translation [NeZero N] (bad : r ∣ N) {ζ : E} (hζ : IsPrimitiveRoot ζ r)
    (u : IntegralFourier.Functions N) :
    translateFrac ι hi 1 one_ne_zero (expandFrac p r (hp).ne_zero
      ((IntegralFourier.padic p) (IntegralFourier.fourier N (onFunctions (r:=r) hn u))).toMul.val) =
      ∏ j ∈ Finset.range r, translateFrac ι hi (ζ^j) (pow_ne_zero _ (hζ.isUnit (hp).ne_zero).ne_zero)
        ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul.val := by
  simp only [padic_fourier_val]
  rw [fourier_onFunctions_val, series_norm_product ι hi hn bad hζ]
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ translateFrac ι hi (ζ^j) _ _)]
  apply Finset.prod_congr rfl
  intro j _
  simp only [seriesBranch, RingHom.comp_apply, rotation]
  rw [forgetful_source (r := r) hn u.toMul.val]

theorem fourier_norm [NeZero N] (bad : r ∣ N) (u : IntegralFourier.Functions N) :
    ((IntegralFourier.padic p) (IntegralFourier.fourier N (onFunctions (r:=r) hn u))).toMul =
      normFrac r ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul := by
  let F := FractionRing ℤ_[p]
  let L := AlgebraicClosure F
  let embed := (algebraMap F L).comp (algebraMap ℤ_[p] F)
  have inj : Injective embed := (algebraMap F L).injective.comp (IsFractionRing.injective _ _)
  let : NeZero (r : F) := ⟨Nat.cast_ne_zero.mpr (hp).ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L r
  apply (normFrac_eq_iff_translation embed inj r (hp) hζ _ _).mpr
  exact fourier_translation embed inj hn bad hζ u

end OggCES.J0.BadHecke
