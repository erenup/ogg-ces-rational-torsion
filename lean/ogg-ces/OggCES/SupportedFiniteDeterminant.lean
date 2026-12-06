import OggCES.SupportedGeometricFactor

/-! The cyclotomic determinant descends to the real arithmetic quotient
when the phase of the level is included among the constants. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup Matrix
open scoped MatrixGroups

def orbitConstant (c : algebraicConstants) : orbitTower :=
  ⟨HahnSeries.C (c:ℂ),Subfield.subset_closure (Or.inl ⟨c,rfl⟩)⟩

theorem orbitConstant_injective : Injective orbitConstant := by
  intro a b h
  exact Subtype.ext (HahnSeries.C_injective (congrArg Subtype.val h))

theorem orbitGalois_constant (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (c : algebraicConstants) :
    orbitGalois σ (orbitConstant c) = orbitConstant (σ c) := by
  apply Subtype.ext
  change coefficientEquiv (complexLift σ).toRingEquiv (HahnSeries.C (c:ℂ)) = _
  rw [show coefficientEquiv (complexLift σ).toRingEquiv (HahnSeries.C (c:ℂ)) =
    HahnSeries.C (complexLift σ (c:ℂ)) from
    HahnSeries.map_single (Γ := ℚ) (a := 0) (r := (c:ℂ)) (complexLift σ).toRingHom.toZeroHom,complexLift_agrees]
  rfl

theorem orbitGeometric_constant (g : SL(2,ℤ)) (c : algebraicConstants) :
    orbitGeometric g (orbitConstant c) = orbitConstant c := by
  apply orbitIntoTower.injective
  rw [orbitGeometric_inclusion]
  have e : orbitIntoTower (orbitConstant c) = (constantGenerator c).value :=
    Subtype.ext (constantGenerator_val c).symm
  rw [e]
  exact constant_mem_levelOne c g⁻¹ trivial

namespace FiniteArithmeticSupport

variable (S : FiniteArithmeticSupport) {M : ℕ} (hm : 0 < M) (m : ℕ+)
  (phase : orbitConstant (algebraicPhase m) ∈ S.field)

theorem determinant_eq_of_quotient_eq (phase : orbitConstant (algebraicPhase m) ∈ S.field) {σ τ : algebraicConstants ≃ₐ[ℚ] algebraicConstants}
    (eqn : S.arithmeticQuotient hm σ = S.arithmeticQuotient hm τ) :
    levelDeterminant m σ = levelDeterminant m τ := by
  let z : S.field := ⟨_,phase⟩
  have mem : z ∈ S.E M := (S.mem_E_iff M _).2 (fun g _ ↦ by
    have e := congrArg orbitIntoTower (orbitGeometric_constant g⁻¹ (algebraicPhase m))
    rw [orbitGeometric_inclusion] at e
    simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using e)
  have e := congrArg (fun t : S.E M ↦ t.val.val) (AlgEquiv.congr_fun eqn (⟨z,mem⟩ : S.E M))
  change orbitGalois σ (orbitConstant _) = orbitGalois τ (orbitConstant _) at e
  rw [orbitGalois_constant,orbitGalois_constant] at e
  apply Units.ext
  apply ZMod.val_injective
  apply (algebraicPhase_primitive m).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact ((algebraicPhase_primitive m).autToPow_spec ℚ σ).trans
    ((orbitConstant_injective e).trans ((algebraicPhase_primitive m).autToPow_spec ℚ τ).symm)

private def descendHom {G H A : Type*} [Monoid G] [Monoid H] [Monoid A]
    (π : G →* H) (f : G →* A) (s : H → G) (hs : Function.RightInverse s π)
    (stable : ∀ {a b}, π a = π b → f a = f b) : H →* A where
  toFun x := f (s x)
  map_one' := (stable ((hs 1).trans (map_one π).symm)).trans (map_one f)
  map_mul' a b := (stable (show π (s (a*b)) = π (s a * s b) by
    rw [hs, map_mul, hs, hs])).trans (map_mul f _ _)

def determinant (phase : orbitConstant (algebraicPhase m) ∈ S.field) :
    (S.E M ≃ₐ[S.K hm] S.E M) →* (ZMod m)ˣ :=
  descendHom (S.arithmeticQuotient hm) (levelDeterminant m) (S.lift hm) (S.lift_spec hm)
    (fun eqn ↦ S.determinant_eq_of_quotient_eq hm m phase eqn)

theorem determinant_quotient (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    S.determinant hm m phase (S.arithmeticQuotient hm σ) = levelDeterminant m σ :=
  S.determinant_eq_of_quotient_eq hm m phase (S.lift_spec hm _)

theorem determinant_one_slash {σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants}
    (unit : levelDeterminant m σ = 1) (level : ∀ z : S.field, orbitIntoTower z.val ∈ principalFixed m)
    (g : SL(2,ℤ)) (z : S.field) :
    orbitGalois σ (orbitGeometric g z.val) = orbitGeometric g (orbitGalois σ z.val) := by
  change orbitGalois σ (orbitRightSlash g⁻¹ z.val) = orbitRightSlash g⁻¹ (orbitGalois σ z.val)
  apply orbit_reciprocity_at_level (m := m) σ _ _ _ _ (level (S.absolute σ z))
  simp [unit,determinantConjugate]

theorem determinant_one_root {ℓ : ℕ} (large : 1 < ℓ) (dl : ℓ ∣ (m:ℕ))
    {σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants} (unit : levelDeterminant m σ = 1)
    {v : orbitTower} (hv : v^ℓ = 1) : orbitGalois σ v = v := by
  have hl : 0 < ℓ := by omega
  let _ : NeZero ℓ := ⟨hl.ne'⟩
  let n : ℕ+ := ⟨ℓ,hl⟩
  let _ : NeZero (n:ℕ) := ⟨n.property.ne'⟩
  have l : levelDeterminant n σ = 1 := by rw [← levelDeterminant_compatible (m := m) (n := n) dl,unit,map_one]
  let η := algebraicPhase n
  have eta : σ η = η := by
    have t := (algebraicPhase_primitive n).autToPow_spec ℚ σ
    change η^((levelDeterminant n σ).val.val) = σ η at t
    rw [l] at t
    change η^(1 : ZMod (n:ℕ)).val = σ η at t
    rw [ZMod.val_one'' (by change ℓ ≠ 1; omega),pow_one] at t
    exact t.symm
  have prim : IsPrimitiveRoot (orbitConstant η) ℓ :=
    ((RationalTranslation.phase_primitive hl).map_of_injective (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient))
      HahnSeries.C_injective).of_map_of_injective (f := orbitTower.subtype) Subtype.val_injective
  obtain ⟨a,_,e⟩ := prim.eq_pow_of_pow_eq_one hv
  rw [← e,map_pow,orbitGalois_constant,eta]

end FiniteArithmeticSupport
end OggCES.J0.CongruenceFourier
