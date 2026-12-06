module

public import OggCES.GammaZeroArithmeticField
public import OggCES.FiniteOrbitCore
public import OggCES.ProjectivePrincipalLevel

/-! Arithmetic j-orbits of all levels are exactly the union of the fixed
fields of the normal cores of the Γ₀(N) in the full Fourier tower. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup UpperHalfPlane ModularForm
open scoped MatrixGroups

abbrev coreFixed (n : ℕ+) := slashFixed (Gamma0 n).normalCore

private theorem orbitBranch_eq {n : ℕ} (hn : 0 < n) (g : SL(2,ℤ)) :
    orbitSlashValue hn (QuotientGroup.mk g) = modularGroupAction g (dilatedJGenerator n hn).value := by
  change modularSlash _ _ = modularSlash g⁻¹ _
  rw [modularSlash_value, modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  simpa only [TowerGenerator.slash, SL_slash_apply, dilatedJGenerator, neg_zero, zpow_zero, mul_one, analyticJBranch] using
    analyticJBranch_mk hn g z

theorem orbit_action_mem {n : ℕ} (hn : 0 < n) (g : SL(2,ℤ)) :
    (modularGroupAction g (dilatedJGenerator n hn).value).val ∈ orbitTower := by
  rw [← orbitBranch_eq hn g, ← laurentAt_branch]
  exact Subfield.subset_closure (Or.inr ⟨⟨n,hn⟩,_,rfl⟩)

theorem levelOne_le_orbit : (slashFixed ⊤).map tower.subtype ≤ orbitTower := by
  rw [levelOne_fixed_field]
  apply Subfield.closure_le.mpr
  rintro _ (⟨c,rfl⟩ | rfl)
  · exact Subfield.subset_closure (Or.inl ⟨c,rfl⟩)
  · simpa using orbit_action_mem one_pos 1

private theorem stabilizer_jN (n : ℕ+) :
    FiniteOrbit.stabilizer modularGroupAction (dilatedJGenerator n n.property).value = Gamma0 n := by
  ext g
  change modularSlash g⁻¹ _ = _ ↔ _
  exact (dilatedJ_fixed_iff (d := (n:ℕ)) n.property g⁻¹).trans (Gamma0 (n:ℕ)).inv_mem_iff

theorem coreFixed_le_orbit (n : ℕ+) : coreFixed n ≤ orbitTower.comap tower.subtype := by
  let a := (dilatedJGenerator n n.property).value
  change slashFixed (Gamma0 n).normalCore ≤ _
  rw [← finiteOrbit_fixed_eq, ← stabilizer_jN n, FiniteOrbit.normalCore_eq_pointwise]
  apply FiniteOrbit.fixed_pointwise_le _ (modularGroupAction_finite_orbit a)
  · rw [finiteOrbit_fixed_eq]
    exact fun x hx ↦ levelOne_le_orbit ⟨x,hx,rfl⟩
  · rintro _ ⟨g,rfl⟩
    exact orbit_action_mem n.property g
  · exact fun x _ ↦ modularGroupAction_finite_orbit x

private theorem orbitBranch_coreFixed (n : ℕ+) (c : GammaZeroCosets n) :
    orbitSlashValue n.property c ∈ coreFixed n := by
  change _ ∈ slashFixed (Gamma0 n).normalCore
  rw [← finiteOrbit_fixed_eq, ← stabilizer_jN n, FiniteOrbit.normalCore_eq_pointwise]
  intro g hg
  exact hg _ ⟨c.out,rfl⟩

private theorem coreFixed_directed : Directed (· ≤ ·) coreFixed := by
  have mono {n m : ℕ+} (d : (n:ℕ) ∣ (m:ℕ)) : coreFixed n ≤ coreFixed m :=
    fun _ hx g hg ↦ hx g (gammaZeroCore_antitone d hg)
  exact fun n m ↦ ⟨n*m,mono (dvd_mul_right _ _),mono (dvd_mul_left _ _)⟩

theorem mem_orbit_iff_core (x : tower) : x.val ∈ orbitTower ↔ ∃ n, x ∈ coreFixed n := by
  constructor
  · let F := ⨆ n, coreFixed n
    have sub : orbitTower ≤ F.map tower.subtype := by
      apply Subfield.closure_le.mpr
      rintro _ (⟨a,rfl⟩ | ⟨n,c,rfl⟩)
      · exact ⟨(constantGenerator a).value,le_iSup coreFixed 1 (fun g _ ↦ constant_mem_levelOne a g trivial),
          constantGenerator_val a⟩
      · exact ⟨_, le_iSup coreFixed n (orbitBranch_coreFixed n c), (laurentAt_branch n.property c).symm⟩
    intro hx
    obtain ⟨y,hy,e⟩ := sub hx
    have eq : y = x := Subtype.ext e
    exact (Subfield.mem_iSup_of_directed coreFixed_directed).mp (eq ▸ hy : x ∈ F)
  · rintro ⟨n,hn⟩
    exact coreFixed_le_orbit n hn

end OggCES.J0.CongruenceFourier

