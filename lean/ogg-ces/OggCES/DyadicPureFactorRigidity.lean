import OggCES.DyadicPrincipalNormalization

/-! # Detecting invariance on the two factors of the principal congruence quotient -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier CubicCharacter
open scoped MatrixGroups

/-- On an odd local special linear group an invariant square has invariant root.
The ratio of two such roots is a sign, giving a character of this group. -/
theorem local_fixed_of_square {r e : ℕ} [Fact r.Prime] (he : 0 < e) (odd : Odd r)
    {K : Type*} [Field K] (A : SL(2,ZMod (r^e)) →* (K ≃+* K)) (z : K) (nz : z ≠ 0)
    (fix : ∀ g, A g (z^2) = z^2) (g : SL(2,ZMod (r^e))) : A g z = z := by
  let s (a : SL(2,ZMod (r^e))) := A a z/z
  have sq (a) : (s a)^2 = 1 := by
    change (A a z / z)^2 = 1
    rw [div_pow, ← map_pow, fix, div_self (pow_ne_zero _ nz)]
  have fixed (a b) : A a (s b) = s b := by
    rcases sq_eq_one_iff.mp (sq b) with h | h <;> simp [h]
  let χ : SL(2,ZMod (r^e)) →* rootsOfUnity 2 K :=
    { toFun := fun a ↦ ⟨Units.mk0 (s a) (div_ne_zero ((map_ne_zero _).mpr nz) nz),
        (mem_rootsOfUnity' _ _).mpr (sq a)⟩
      map_one' := Subtype.ext (Units.ext (by change A 1 z / z = 1; rw [map_one]; exact div_self nz))
      map_mul' := fun a b ↦ Subtype.ext (Units.ext (by
        change A (a*b) z/z = s a * s b
        rw [map_mul]
        change A a (A b z)/z = _
        calc
          _ = A a (s b*z)/z := by rw [show s b*z = A b z from div_mul_cancel₀ _ nz]
          _ = _ := by rw [map_mul, fixed, mul_div_assoc, mul_comm])) }
  have pg : IsPGroup 2 (rootsOfUnity 2 K) := fun t ↦
    ⟨1, by
      rw [pow_one]
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      exact (mem_rootsOfUnity _ _).mp t.property⟩
  have eh : χ g = 1 := DFunLike.congr_fun (sl_no_two_character he odd pg χ) g
  have ratio : A g z / z = 1 := congrArg (fun y : rootsOfUnity 2 K ↦ (y.val : K)) eh
  exact (div_eq_one_iff_eq nz).mp ratio

variable {r e M m : ℕ} [Fact r.Prime] [NeZero m]

omit [Fact r.Prime] [NeZero m] in
theorem projection_pure_local (g : Gamma0 M) (hg : g.val ∈ Gamma m) :
    levelProjection r e M m g = localInProjective r e M m (reduceOn M (r^e) g) := by
  apply congrArg (projectivize r e M m)
  exact Prod.ext (by rfl) (Subtype.ext (Gamma_mem'.mp hg))

omit [Fact r.Prime] [NeZero m] in
theorem projection_pure_image (g : Gamma0 M) (hg : g.val ∈ Gamma (r^e)) :
    levelProjection r e M m g = imageInProjective r e M m ((reduceOn M m).rangeRestrict g) := by
  apply congrArg (projectivize r e M m)
  exact Prod.ext (Gamma_mem'.mp hg) rfl

omit [NeZero m] in
theorem pure_local_lift (he : 0 < e) (dvd : M ∣ m) (cop : r.Coprime m) (a : SL(2,ZMod (r^e))) :
    ∃ g : Gamma0 M, g.val ∈ Gamma m ∧ levelProjection r e M m g = localInProjective r e M m a := by
  obtain ⟨g, eqn⟩ := pairReduction_surjective he dvd cop (a, 1)
  exact ⟨g, Gamma_mem'.mpr (congrArg (fun p : productGroup r e M m ↦ p.2.val) eqn),
    congrArg (projectivize r e M m) eqn⟩

omit [NeZero m] in
theorem pure_image_lift (he : 0 < e) (dvd : M ∣ m) (cop : r.Coprime m) (b : levelImage M m) :
    ∃ g : Gamma0 M, g.val ∈ Gamma (r^e) ∧ levelProjection r e M m g = imageInProjective r e M m b := by
  obtain ⟨g, eqn⟩ := pairReduction_surjective he dvd cop (1, b)
  exact ⟨g, Gamma_mem'.mpr (congrArg Prod.fst eqn), congrArg (projectivize r e M m) eqn⟩

/-- If the square is fixed on the local factor and the element itself on the
complementary factor, the element belongs to the lower fixed field. -/
theorem fixed_of_pure_components (he : 0 < e) (odd : Odd r) (dvd : M ∣ m) (cop : r.Coprime m)
    (z : tower) (nz : z ≠ 0) (hz : z ∈ principalFixed (principalLevel r e m))
    (localSq : ∀ g : Gamma0 M, g.val ∈ Gamma m → modularGroupAction g.val (z^2) = z^2)
    (other : ∀ g : Gamma0 M, g.val ∈ Gamma (r^e) → modularGroupAction g.val z = z) :
    z ∈ slashFixed (Gamma0 M) := by
  let ρ := projectiveSlash he dvd cop
  let Z : principalFixed (principalLevel r e m) := ⟨z, hz⟩
  let A := ρ.comp (localInProjective r e M m)
  have localFix (a : SL(2,ZMod (r^e))) : A a Z = Z := by
    apply local_fixed_of_square he odd A Z (fun h ↦ nz (congrArg Subtype.val h))
    intro b
    obtain ⟨g, hg, eqn⟩ := pure_local_lift he dvd cop b
    change ρ (localInProjective r e M m b) (Z^2) = Z^2
    rw [← eqn, show ρ (levelProjection r e M m g) = _ from projectiveSlash_projection he dvd cop g]
    exact Subtype.ext (localSq g hg)
  have compFix (b : levelImage M m) : ρ (imageInProjective r e M m b) Z = Z := by
    obtain ⟨g, hg, eqn⟩ := pure_image_lift he dvd cop b
    rw [← eqn, show ρ (levelProjection r e M m g) = _ from projectiveSlash_projection he dvd cop g]
    exact Subtype.ext (other g hg)
  have full (g : Gamma0 M) : modularGroupAction g.val z = z := by
    have split : levelProjection r e M m g = localInProjective r e M m (reduceOn M (r^e) g) *
        imageInProjective r e M m ((reduceOn M m).rangeRestrict g) := by
      change projectivize r e M m (_, _) = projectivize r e M m (_, 1) * projectivize r e M m (1, _)
      rw [← map_mul]
      simp
    have h : ρ (levelProjection r e M m g) Z = Z := by
      rw [split, map_mul]
      change A _ (ρ _ Z) = Z
      rw [compFix, localFix]
    rw [show ρ (levelProjection r e M m g) = _ from projectiveSlash_projection he dvd cop g] at h
    exact congrArg Subtype.val h
  intro g hg
  simpa only [modularGroupAction, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv] using
    full (⟨g⁻¹, (Gamma0 M).inv_mem hg⟩ : Gamma0 M)

end OggCES.J0.DyadicCohomology

