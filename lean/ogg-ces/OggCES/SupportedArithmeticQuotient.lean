import OggCES.SupportedGeometricQuotient

/-! The actual arithmetic Galois quotient on the geometric fixed field;
its invariant field consists precisely of the rational lower-level
Fourier functions contained in the finite field. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
open Function CongruenceSubgroup
open scoped MatrixGroups

variable (S : FiniteArithmeticSupport) {M : ℕ} (hm : 0 < M)

def restricted : (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (S.E M ≃+* S.E M) where
  toFun σ :=
    { toFun x := ⟨_,S.E_stable M hm σ x.property⟩
      invFun x := ⟨_,S.E_stable M hm σ⁻¹ x.property⟩
      left_inv x := by
        apply Subtype.ext
        change (S.absolute σ⁻¹ * S.absolute σ) x.val = x.val
        rw [← map_mul,inv_mul_cancel,map_one]; rfl
      right_inv x := by
        apply Subtype.ext
        change (S.absolute σ * S.absolute σ⁻¹) x.val = x.val
        rw [← map_mul,mul_inv_cancel,map_one]; rfl
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_mul' x y := Subtype.ext (map_mul _ _ _) }
  map_one' := RingEquiv.ext fun x ↦ Subtype.ext (RingEquiv.congr_fun (map_one S.absolute) x.val)
  map_mul' g h := RingEquiv.ext fun x ↦ Subtype.ext (RingEquiv.congr_fun (map_mul S.absolute g h) x.val)

theorem restricted_coe (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : S.E M) :
    (S.restricted hm σ x).val.val = orbitGalois σ x.val.val := rfl

theorem finite_arithmetic : Finite (S.restricted hm).range := by
  let _ := FiniteStableField.finite_image orbitGaloisAction S.arith S.finite
  let res (g : S.absolute.range) : (S.restricted hm).range := (S.restricted hm).rangeRestrict g.property.choose
  refine Finite.of_surjective res (fun t ↦ ?_)
  obtain ⟨σ,e⟩ := t.property
  let g := S.absolute.rangeRestrict σ
  refine ⟨g,Subtype.ext ?_⟩
  rw [← e]
  apply RingEquiv.ext
  intro x
  apply Subtype.ext
  exact RingEquiv.congr_fun g.property.choose_spec x.val

abbrev K := FixedPoints.subfield (S.restricted hm).range (S.E M)

private abbrev quotientAction {G F : Type*} [Group G] [Field F]
    (action : G →* (F ≃+* F)) : G →* (F ≃ₐ[FixedPoints.subfield action.range F] F) :=
  (MulSemiringAction.toAlgAut action.range (FixedPoints.subfield action.range F) F).comp action.rangeRestrict

abbrev arithmeticQuotient := quotientAction (S.restricted hm)

theorem arithmetic_surjective : Surjective (S.arithmeticQuotient hm) := by
  let _ := S.finite_arithmetic hm
  exact (FixedPoints.toAlgAut_surjective (S.restricted hm).range _).comp (S.restricted hm).rangeRestrict_surjective

theorem arithmetic_galois : FiniteDimensional (S.K hm) (S.E M) ∧ IsGalois (S.K hm) (S.E M) := by
  let _ := S.finite_arithmetic hm
  exact ⟨inferInstance,inferInstance⟩

def lift (g : S.E M ≃ₐ[S.K hm] S.E M) := (S.arithmetic_surjective hm g).choose

theorem lift_spec (g : S.E M ≃ₐ[S.K hm] S.E M) : S.arithmeticQuotient hm (S.lift hm g) = g :=
  (S.arithmetic_surjective hm g).choose_spec

theorem lift_apply (g : S.E M ≃ₐ[S.K hm] S.E M) (v : S.E M) :
    orbitGalois (S.lift hm g) v.val.val = (g v).val.val :=
  congrArg (fun t : S.E M ↦ t.val.val) (AlgEquiv.congr_fun (S.lift_spec hm g) v)

private theorem fixed_iff_image {G F T : Type*} [Group G] [Field F] (act : G →* (F ≃+* F))
    (embed : F → T) (inj : Injective embed) (lifted : G → T → T)
    (sq : ∀ g x, embed (act g x) = lifted g (embed x)) (x : F) :
    x ∈ FixedPoints.subfield act.range F ↔ ∀ g, lifted g (embed x) = embed x := by
  constructor
  · intro h g
    exact (sq g x).symm.trans (congrArg embed (show act g x = x from h (act.rangeRestrict g)))
  · intro h u
    obtain ⟨g, e⟩ := u.property
    change u.val x = x
    rw [← e]
    exact inj ((sq g x).trans (h g))

private theorem fixed_on_orbit (v : S.E M) : v ∈ S.K hm ↔
    ∀ σ, orbitGalois σ v.val.val = v.val.val :=
  fixed_iff_image (S.restricted hm) (fun a : S.E M ↦ a.val.val)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun σ ↦ orbitGalois σ)
    (S.restricted_coe hm) v

private theorem subfield_inclusion_val {F : Type*} [Field F] {A B : Subfield F} (h : A ≤ B) (x : A) :
    (Subfield.inclusion h x).val = x.val := rfl

private theorem orbitIntoTower_val (x : orbitTower) : (orbitIntoTower x).val = x.val :=
  subfield_inclusion_val (A := orbitTower) (B := tower) orbitTower_le x

private theorem orbitGalois_val (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : orbitTower) :
    (orbitGalois σ x).val = coefficientEquiv (complexLift σ).toRingEquiv x.val := rfl

private theorem fixed_iff_coefficient (x : orbitTower) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    orbitGalois σ x = x ↔ coefficientEquiv (complexLift σ).toRingEquiv (orbitIntoTower x).val =
        (orbitIntoTower x).val := by
  rw [orbitIntoTower_val, ← orbitGalois_val]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

private theorem rational_orbit_iff (hm : 0 < M) (x : orbitTower) (hx : orbitIntoTower x ∈ slashFixed (Gamma0 M)) :
    (∀ σ, orbitGalois σ x = x) ↔
      ∃ a : IntegralFourier.jField M, (rationalFixedEmbedding M a).val = orbitIntoTower x := by
  apply Iff.trans _ (gammaZero_rational_fixed hm (orbitIntoTower x))
  exact ⟨fun h ↦ ⟨hx, fun σ ↦ (fixed_iff_coefficient x σ).mp (h σ)⟩,
    fun h σ ↦ (fixed_iff_coefficient x σ).mpr (h.2 σ)⟩

theorem mem_K_iff (v : S.E M) : v ∈ S.K hm ↔
    ∃ a : IntegralFourier.jField M, (rationalFixedEmbedding M a).val = orbitIntoTower v.val.val :=
  (S.fixed_on_orbit hm v).trans (rational_orbit_iff hm _ ((S.mem_E_iff M _).mp v.property))

end OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
