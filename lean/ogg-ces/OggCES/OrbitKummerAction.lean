import OggCES.OddTowerRoots
import OggCES.KummerGalois
import OggCES.GammaZeroRationalFixed

/-! The modular action on the arithmetic orbit field, on its units,
and on ratios of conjugate Kummer roots. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup
open scoped MatrixGroups

abbrev orbitRightSlash (g : SL(2,ℤ)) := orbitCompletedSlash (integralToCompletion g)

private theorem inclusion_restriction {F : Type*} [Field F] {S T : Subfield F}
    (le : S ≤ T) (s : S →+* S) (f g : T ≃+* T)
    (hs : ∀ x : S, (s x).val = (f (Subfield.inclusion le x)).val) (fg : f = g) (x : S) :
    Subfield.inclusion le (s x) = g (Subfield.inclusion le x) := by
  subst g
  exact Subtype.ext (hs x)

theorem orbitRightSlash_inclusion (g : SL(2,ℤ)) (x : orbitTower) :
    Subfield.inclusion orbitTower_le (orbitRightSlash g x) = modularSlash g (Subfield.inclusion orbitTower_le x) :=
  inclusion_restriction (S := orbitTower) (T := tower) orbitTower_le (orbitRightSlash g)
    (completedSlash (integralToCompletion g)) (modularSlash g)
    (orbit_completed_val (integralToCompletion g)) (completedSlash_integral g) x

private theorem orbitRightSlash_one (x : orbitTower) : orbitRightSlash 1 x = x := by
  apply (Subfield.inclusion orbitTower_le).injective
  rw [orbitRightSlash_inclusion,modularSlash_one]

private theorem orbitRightSlash_mul (g h : SL(2,ℤ)) (x : orbitTower) :
    orbitRightSlash (g*h) x = orbitRightSlash h (orbitRightSlash g x) := by
  apply (Subfield.inclusion orbitTower_le).injective
  rw [orbitRightSlash_inclusion,orbitRightSlash_inclusion,orbitRightSlash_inclusion,modularSlash_mul]

@[instance_reducible] private def gammaUnitAction (N : ℕ) : MulDistribMulAction (Gamma0 N) orbitTowerˣ where
  smul g := Units.map (orbitRightSlash (g.val)⁻¹).toMonoidHom
  one_smul x := Units.ext (by change orbitRightSlash (1:SL(2,ℤ))⁻¹ x.val = x.val; rw [inv_one,orbitRightSlash_one])
  mul_smul g h x := Units.ext (by
    change orbitRightSlash (g.val*h.val)⁻¹ x.val = orbitRightSlash g.val⁻¹ (orbitRightSlash h.val⁻¹ x.val)
    rw [mul_inv_rev,orbitRightSlash_mul])
  smul_one g := map_one (Units.map (orbitRightSlash (g.val)⁻¹).toMonoidHom)
  smul_mul g x y := map_mul (Units.map (orbitRightSlash (g.val)⁻¹).toMonoidHom) x y

theorem orbitGalois_rootOfUnity {n : ℕ} (hn : 0 < n) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (cycl : ∀ c : algebraicConstants, c^n = 1 → σ c = c^4) {y : orbitTower} (h : y^n = 1) :
    orbitGalois σ y = y^4 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let m : ℕ+ := ⟨n,hn⟩
  let c := algebraicPhase m
  have prim : IsPrimitiveRoot (HahnSeries.C (c:ℂ) : PuiseuxAmbient) n :=
    (RationalTranslation.phase_primitive hn).map_of_injective (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient))
      HahnSeries.C_injective
  have hy : y.val^n = 1 := by change orbitTower.subtype y ^ n = 1; rw [← map_pow,h,map_one]
  obtain ⟨k,_,eqn⟩ := prim.eq_pow_of_pow_eq_one hy
  have eqc : (complexLift σ) (c:ℂ) = (c:ℂ)^4 := by
    rw [complexLift_agrees,cycl c (algebraicPhase_primitive m).pow_eq_one]; rfl
  apply Subtype.ext
  change coefficientEquiv _ y.val = y.val^4
  rw [← eqn,map_pow]
  have cc : coefficientEquiv (complexLift σ).toRingEquiv (HahnSeries.C (c:ℂ)) =
      (HahnSeries.C (c:ℂ) : PuiseuxAmbient)^4 := by
    rw [← map_pow]
    exact (HahnSeries.map_single (Γ := ℚ) (a := 0) (r := (c:ℂ)) (complexLift σ).toRingHom.toZeroHom).trans
      (congrArg (HahnSeries.single 0) eqc)
  rw [cc,pow_right_comm]

/-- A coefficient conjugate of a radical fixed up to roots of unity
is fixed at the same principal level. -/
theorem orbitGalois_preserves_root_level {n : ℕ} (hn : 0 < n) (x : orbitTower)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (fixed : orbitGalois σ (x^n) = x^n)
    {m : ℕ+} (level : Subfield.inclusion orbitTower_le x ∈ principalFixed m) :
    Subfield.inclusion orbitTower_le (orbitGalois σ x) ∈ principalFixed m := by
  let inc := Subfield.inclusion orbitTower_le
  by_cases z : x = 0
  · rw [z,map_zero,map_zero]; exact Subfield.zero_mem _
  have nz : inc x ≠ 0 := (map_ne_zero inc).mpr z
  let u := inc (orbitGalois σ x) / inc x
  have root : u^n = 1 := by
    rw [show u = _ / inc x from rfl,div_pow,← map_pow,← map_pow,← map_pow,fixed,div_self ((map_ne_zero inc).mpr (pow_ne_zero n z))]
  have c : u ∈ slashFixed ⊤ := rootOfUnity_fixed hn root
  have cu : u ∈ principalFixed m := fun g _ ↦ c g trivial
  change inc (orbitGalois σ x) ∈ principalFixed m
  rw [← div_mul_cancel₀ (inc (orbitGalois σ x)) nz]
  exact (principalFixed m).mul_mem cu level

/-- Inner determinant covariance at the single chosen radical kills its
Γ₀(N) Kummer character whenever the fourth power acts on μℓ. -/
theorem root_fixed_of_square_covariance {N ℓ : ℕ} (hp : ℓ.Prime) (large : 5 ≤ ℓ)
    (x : orbitTower) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (t : Gamma0 N)
    (modular : Subfield.inclusion orbitTower_le (x^ℓ) ∈ slashFixed (Gamma0 N))
    (fixed : orbitGalois σ (x^ℓ) = x^ℓ)
    (cycl : ∀ c : algebraicConstants, c^ℓ = 1 → σ c = c^4)
    (cov : ∀ g ∈ Gamma0 N, orbitGalois σ (orbitRightSlash g x) =
      orbitRightSlash (t.val⁻¹*g*t.val) (orbitGalois σ x)) :
    Subfield.inclusion orbitTower_le x ∈ slashFixed (Gamma0 N) := by
  by_cases z : x = 0
  · rw [z,map_zero]; exact Subfield.zero_mem _
  let _ := gammaUnitAction N
  let u := Units.mk0 x z
  let τ := Units.mapEquiv (orbitGalois σ).toMulEquiv
  have cop : Nat.Coprime 3 ℓ := hp.coprime_iff_not_dvd.mpr (by intro d; have := Nat.le_of_dvd (by decide : 0 < 3) d; omega) |>.symm
  have fix := KummerGalois.fixed_root_of_inner_action_at_root (Q := Gamma0 N) ℓ 3 cop u (σ := τ) (t := t⁻¹)
  have res : ∀ g : Gamma0 N, g • u = u := by
    apply fix
    · intro g
      apply Units.ext
      apply (Subfield.inclusion orbitTower_le).injective
      change Subfield.inclusion orbitTower_le (orbitRightSlash g.val⁻¹ (x^ℓ)) = _
      exact (orbitRightSlash_inclusion _ _).trans (modular _ ((Gamma0 N).inv_mem g.property))
    · intro g ζ hz
      apply Units.ext
      apply (Subfield.inclusion orbitTower_le).injective
      change Subfield.inclusion orbitTower_le (orbitRightSlash g.val⁻¹ ζ.val) = _
      rw [orbitRightSlash_inclusion]
      apply rootOfUnity_fixed hp.pos _ _ trivial
      rw [← map_pow,show ζ.val^ℓ = 1 from congrArg Units.val hz,map_one]
    · intro g
      apply Units.ext
      change orbitGalois σ (orbitRightSlash g.val⁻¹ x) =
        orbitRightSlash ((t⁻¹*g*(t⁻¹)⁻¹).val)⁻¹ (orbitGalois σ x)
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc] using cov g.val⁻¹ ((Gamma0 N).inv_mem g.property)
    · intro ζ hζ
      exact Units.ext (orbitGalois_rootOfUnity hp.pos σ cycl (congrArg Units.val hζ))
    · exact ⟨1,fun _ ↦ smul_one _,by simpa only [one_pow,mul_one] using Units.ext fixed⟩
  intro g hg
  have h := congrArg Units.val (res (⟨g⁻¹,(Gamma0 N).inv_mem hg⟩ : Gamma0 N))
  change orbitRightSlash (g⁻¹)⁻¹ x = x at h
  rw [inv_inv] at h
  rw [← orbitRightSlash_inclusion,h]

end OggCES.J0.CongruenceFourier
