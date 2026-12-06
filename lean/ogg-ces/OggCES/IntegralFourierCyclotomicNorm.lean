import OggCES.FourierNormComparison
import OggCES.CongruenceTowerTranslation

/-! # From the complex translation product of an integral Fourier fraction to its ℓ-adic norm -/

noncomputable section
namespace OggCES.J0.IntegralFourier

open PowerSeries Function Weierstrass CongruenceFourier

/-- Coefficient specialization followed by q ↦ uq. -/
def rotateFraction {L : Type*} [Field L] [CharZero L] (u : Lˣ) :
    K →+* FractionRing (PowerSeries L) :=
  IsFractionRing.lift (g := (algebraMap _ (FractionRing (PowerSeries L))).comp
    ((rescale u.val).comp (PowerSeries.map (Int.castRingHom L)))) ((IsFractionRing.injective _ _).comp
    ((injective_rescale_nonzero u.val u.ne_zero).comp (PowerSeries.map_injective _ Int.cast_injective)))

theorem rotateFraction_series {L : Type*} [Field L] [CharZero L] (u : Lˣ) (A : PowerSeries ℤ) :
    rotateFraction u (algebraMap _ K A) =
      algebraMap _ (FractionRing (PowerSeries L)) (rescale u.val (A.map (Int.castRingHom L))) :=
  IsFractionRing.lift_algebraMap _ _

theorem rotateFraction_one {L : Type*} [Field L] [CharZero L] (x : K) :
    rotateFraction (1 : Lˣ) x = specialize L x := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) x
  simp only [map_div₀,rotateFraction_series,Units.val_one,rescale_one,RingHom.id_apply,specialize_series]

theorem rotateFraction_complex (u : ℂˣ) (x : K) :
    rotate u (specialize ℂ x) = rotateFraction u x := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) x
  simp only [map_div₀,specialize_series,rotate_series,rotateFraction_series]

private def changeField {L M : Type*} [Field L] [Field M] (σ : L →+* M) :
    FractionRing (PowerSeries L) →+* FractionRing (PowerSeries M) :=
  IsFractionRing.lift (g := (algebraMap _ (FractionRing (PowerSeries M))).comp (PowerSeries.map σ))
    ((IsFractionRing.injective _ _).comp (PowerSeries.map_injective σ σ.injective))

private theorem changeField_series {L M : Type*} [Field L] [Field M] (σ : L →+* M) (S : PowerSeries L) :
    changeField σ (algebraMap _ (FractionRing (PowerSeries L)) S) =
      algebraMap _ (FractionRing (PowerSeries M)) (S.map σ) := IsFractionRing.lift_algebraMap _ _

private theorem changeField_rotate {L M : Type*} [Field L] [Field M] [CharZero L] [CharZero M]
    (σ : L →+* M) (u : Lˣ) (x : K) :
    changeField σ (rotateFraction u x) = rotateFraction (Units.map σ.toMonoidHom u) x := by
  have single (A : PowerSeries ℤ) : (rescale u.val (A.map (Int.castRingHom L))).map σ =
      rescale (σ u.val) (A.map (Int.castRingHom M)) := by
    ext n
    simp only [coeff_map,coeff_rescale,map_mul,map_pow,map_intCast,Int.coe_castRingHom]
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) x
  simp only [map_div₀,rotateFraction_series,changeField_series,single,Units.coe_map]
  rfl

private theorem padic_rotate {ℓ : ℕ} [Fact ℓ.Prime] {L : Type*} [Field L] [CharZero L]
    (ι : ℤ_[ℓ] →+* L) (hi : Injective ι) (u : Lˣ) (x : K) :
    translateFrac ι hi u.val u.ne_zero (specialize ℤ_[ℓ] x) = rotateFraction u x := by
  have single (A : PowerSeries ℤ) : (A.map (Int.castRingHom ℤ_[ℓ])).map ι = A.map (Int.castRingHom L) := by
    ext n
    simp
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) x
  simp only [map_div₀,specialize_series,translateFrac_algebraMap,rotateFraction_series,single]

/-- A complex product over all r-th roots of unity determines the normalized
ℓ-adic norm at every prime ℓ, including ℓ = r. -/
theorem norm_at_prime_of_complex_product {r ℓ : ℕ} [Fact ℓ.Prime] (hr : r.Prime)
    (ζ : ℂˣ) (prim : IsPrimitiveRoot ζ.val r) (x y : Kˣ)
    (product : specialize ℂ (substitute r hr.ne_zero y.val) =
      ∏ j ∈ Finset.range r, rotateFraction (ζ^j) x.val) :
    Units.map (specialize ℤ_[ℓ]).toMonoidHom y = normFrac r (Units.map (specialize ℤ_[ℓ]).toMonoidHom x) := by
  let A := algebraicClosure ℚ ℂ
  let a : A := ⟨ζ.val,mem_algebraicClosure_iff.mpr ((prim.isIntegral hr.pos).tower_top (A := ℚ)).isAlgebraic⟩
  let u : Aˣ := Units.mk0 a (fun e ↦ ζ.ne_zero (congrArg Subtype.val e))
  let toC := (algebraicClosure ℚ ℂ).val.toRingHom
  have uc : Units.map toC.toMonoidHom u = ζ := Units.ext rfl
  have pre : rotateFraction (1:Aˣ) (substitute r hr.ne_zero y.val) =
      ∏ j ∈ Finset.range r, rotateFraction (u^j) x.val := by
    apply (changeField toC).injective
    rw [changeField_rotate,map_one,rotateFraction_one,map_prod]
    simpa only [changeField_rotate,map_pow,uc] using product
  let L := AlgebraicClosure (FractionRing ℤ_[ℓ])
  let _ : Algebra.IsAlgebraic ℚ A := algebraicClosure.isAlgebraic ℚ ℂ
  let emb : A →ₐ[ℚ] L := IsAlgClosed.lift
  let v := Units.map emb.toRingHom.toMonoidHom u
  let ι := (algebraMap (FractionRing ℤ_[ℓ]) L).comp (algebraMap ℤ_[ℓ] (FractionRing ℤ_[ℓ]))
  have hi : Injective ι := (algebraMap (FractionRing ℤ_[ℓ]) L).injective.comp (IsFractionRing.injective ℤ_[ℓ] (FractionRing ℤ_[ℓ]))
  have au : IsPrimitiveRoot u.val r := IsPrimitiveRoot.of_map_of_injective (f := toC) prim toC.injective
  have av : IsPrimitiveRoot v.val r := au.map_of_injective emb.injective
  have eqn := congrArg (changeField emb.toRingHom) pre
  simp only [map_prod,changeField_rotate,map_one,map_pow] at eqn
  apply (normFrac_eq_iff_translation ι hi r hr av _ _).mpr
  change translateFrac ι hi 1 one_ne_zero (expandFrac ℓ r hr.ne_zero (specialize ℤ_[ℓ] y.val)) =
    ∏ j ∈ Finset.range r, translateFrac ι hi (v.val^j) _ (specialize ℤ_[ℓ] x.val)
  rw [← specialize_substitute]
  exact ((padic_rotate ι hi (1:Lˣ) _).trans eqn).trans (Finset.prod_congr rfl fun j _ ↦
    (padic_rotate ι hi (v^j) x.val).symm)

end OggCES.J0.IntegralFourier

