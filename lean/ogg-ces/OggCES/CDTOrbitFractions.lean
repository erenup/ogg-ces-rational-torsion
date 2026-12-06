import OggCES.CDTOrbitDenominators
import OggCES.OpenPlaceOrbitNorm

/-! Clearing the denominator of a fraction in the arithmetic j-orbit by the
product of its conjugates under both slash and coefficient automorphisms. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier OpenPlace CongruenceSubgroup
open scoped MatrixGroups

abbrev orbitPolynomials := Subring.closure orbitTowerGenerators

private theorem map_polynomial (φ : orbitTower →+* orbitTower)
    (gens : ∀ x : orbitTower, x.val ∈ orbitTowerGenerators → (φ x).val ∈ orbitTowerGenerators)
    (x : orbitTower) (hx : x.val ∈ orbitPolynomials) : (φ x).val ∈ orbitPolynomials := by
  let S := orbitPolynomials.comap (orbitTower.subtype.comp φ)
  have sub : orbitPolynomials ≤ S.map orbitTower.subtype := by
    apply Subring.closure_le.mpr
    intro y hy
    let v : orbitTower := ⟨y,Subfield.subset_closure hy⟩
    exact ⟨v,Subring.subset_closure (gens v hy),rfl⟩
  obtain ⟨v,hv,e⟩ := sub hx
  exact (Subtype.ext e : v=x) ▸ hv

private theorem subfield_inclusion_val {F : Type*} [Field F] {A B : Subfield F}
    (h : A ≤ B) (x : A) : (Subfield.inclusion h x).val = x.val := rfl

private theorem orbit_inclusion_val (x : orbitTower) : (orbitIntoTower x).val = x.val :=
  subfield_inclusion_val orbitTower_le x

private theorem slash_polynomial (g : SL(2,ℤ)) (x : orbitTower) (hx : x.val ∈ orbitPolynomials) :
    (orbitRightSlash g x).val ∈ orbitPolynomials := by
  apply map_polynomial (orbitRightSlash g) _ _ hx
  rintro v (⟨a,e⟩|⟨N,c,e⟩)
  · refine Or.inl ⟨a,?_⟩
    have eqn : orbitIntoTower v = (constantGenerator a).value :=
      Subtype.ext ((orbit_inclusion_val v).trans (e.trans (constantGenerator_val _).symm))
    rw [← orbit_inclusion_val, orbitRightSlash_inclusion, eqn, constant_mem_levelOne a g trivial,
      constantGenerator_val]
  · refine Or.inr ⟨N,g⁻¹ • c,?_⟩
    have eqn : orbitIntoTower v = orbitSlashValue N.property c :=
      Subtype.ext ((orbit_inclusion_val v).trans (e.trans (laurentAt_branch N.property c)))
    rw [← orbit_inclusion_val, orbitRightSlash_inclusion, eqn, slash_orbitValue N.property c g]
    exact (laurentAt_branch N.property _).symm

private theorem galois_polynomial (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (x : orbitTower) (hx : x.val ∈ orbitPolynomials) : (orbitGalois σ x).val ∈ orbitPolynomials := by
  apply map_polynomial (orbitGalois σ).toRingHom _ _ hx
  rintro v (⟨a,e⟩|⟨N,c,e⟩)
  · refine Or.inl ⟨σ a,?_⟩
    change coefficientEquiv (complexLift σ).toRingEquiv v.val = _
    rw [e]
    exact (HahnSeries.map_single (Γ:=ℚ) (a:=0) (r:=(a:ℂ)) (complexLift σ).toRingHom.toZeroHom).trans
      (congrArg (HahnSeries.single (0:ℚ)) (complexLift_agrees σ a))
  · refine Or.inr ⟨N,OrbitReciprocity.permutation N.property (complexLift σ) c,?_⟩
    change coefficientEquiv (complexLift σ).toRingEquiv v.val = _
    rw [e,laurentAt_galois]
    exact congrArg (laurentAt N.property) (OrbitReciprocity.expansion_permutation N.property (complexLift σ) c).symm

private theorem conjugate_polynomial {x v : orbitTower} (hx : x.val ∈ orbitPolynomials)
    (hv : v ∈ conjugates x) : v.val ∈ orbitPolynomials := by
  obtain ⟨σ,g,rfl⟩ := mem_conjugates.mp hv
  exact slash_polynomial g _ (galois_polynomial σ _ hx)

theorem norm_denominator {x : orbitTower} (hx : x.val ∈ orbitPolynomials) (nz : x≠0) :
    (product x).val ∈ orbitPolynomials ∧ (product x / x).val ∈ orbitPolynomials ∧ product x ≠ 0 := by
  classical
  have mem := mem_conjugates.mpr (self_mem_jointOrbit x)
  have eqn : product x / x = ∏ y ∈ (conjugates x).erase x, y := by
    apply (div_eq_iff nz).2
    exact (Finset.prod_erase_mul _ _ mem).symm
  refine ⟨?_,?_,?_⟩
  · change orbitTower.subtype (∏ y ∈ conjugates x,y) ∈ orbitPolynomials
    rw [map_prod]
    exact orbitPolynomials.prod_mem fun _ h ↦ conjugate_polynomial hx h
  · rw [eqn]
    change orbitTower.subtype (∏ y ∈ (conjugates x).erase x,y) ∈ orbitPolynomials
    rw [map_prod]
    exact orbitPolynomials.prod_mem fun _ h ↦ conjugate_polynomial hx (Finset.mem_of_mem_erase h)
  · apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    obtain ⟨σ,g,rfl⟩ := mem_conjugates.mp hy
    exact (map_ne_zero (orbitRightSlash g)).mpr ((map_ne_zero (orbitGalois σ)).mpr nz)

private theorem norm_principal {N : ℕ} (hn : 0<N) (x : orbitTower) : (product x).val ∈ M N := by
  obtain ⟨k,hk⟩ := product_rational x
  obtain ⟨v,rfl⟩ := (Degeneracy.fourierEquiv one_ne_zero).surjective k
  rw [← hk]
  rw [M,if_neg hn.ne']
  constructor
  · rw [fieldInto_fourier]
    refine ⟨(rationalFixedEmbedding 1 v).val,fun g _ ↦ (rationalFixedEmbedding 1 v).property g ?_,rfl⟩
    exact Gamma0_mem.mpr (Subsingleton.elim _ _)
  · apply Subfield.mem_iInf.mpr
    intro σ
    change coefficientEquiv σ _ = _
    simp only [RingHom.id_apply,fieldInto_val,laurentAt_galois]
    apply congrArg (laurentAt one_pos)
    apply HahnSeries.ext
    funext q
    exact map_ratCast σ _

/-- The numerator and denominator can both be chosen holomorphic orbit
polynomials in the same rational principal layer as the given fraction. -/
theorem principal_orbit_fraction {N : ℕ} (hn : 0<N) {x : PuiseuxAmbient} (hx : x ∈ M N)
    (orb : x ∈ orbitTower) :
    ∃ a ∈ orbitPolynomials, ∃ b ∈ orbitPolynomials, a ∈ M N ∧ b ∈ M N ∧ b≠0 ∧ x = a/b := by
  classical
  by_cases nz : x=0
  · exact ⟨0,orbitPolynomials.zero_mem,1,orbitPolynomials.one_mem,(M N).zero_mem,(M N).one_mem,one_ne_zero,by simp [nz]⟩
  obtain ⟨a,ha,b,hb,eqn⟩ := Subfield.mem_closure_iff.mp orb
  have sub : orbitPolynomials ≤ orbitTower.toSubring := Subring.closure_le.mpr (fun _ h ↦ Subfield.subset_closure h)
  let v : orbitTower := ⟨b,sub hb⟩
  have nb : b ≠ 0 := fun h ↦ nz (by simpa [h] using eqn.symm)
  have nv : v ≠ 0 := fun h ↦ nb (congrArg Subtype.val h)
  obtain ⟨hB,hQ,nB⟩ := norm_denominator (x:=v) hb nv
  have Bn : (product v).val ≠ 0 := fun h ↦ nB (Subtype.ext h)
  have bM := norm_principal hn v
  have num : x * (product v).val = a*(product v / v).val := by
    change x * (product v).val = a*((product v).val/b)
    rw [← eqn]; ring
  exact ⟨x*(product v).val,num ▸ orbitPolynomials.mul_mem ha hQ,(product v).val,hB,
    (M N).mul_mem hx bM,bM,Bn,((mul_div_cancel_right₀ x Bn).symm)⟩

end OggCES.CDT.WeakFields
