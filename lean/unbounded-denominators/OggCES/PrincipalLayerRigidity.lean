module
public import OggCES.ReciprocityCentralRigidity
public import OggCES.PrincipalQuadraticCharacters
public import Mathlib.FieldTheory.Fixed

/-! Rigidity of the full principal layer over its projective orbit coordinates. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Function Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal

/-- The actual left modular action restricted to the entire principal layer. -/
def principalAction (m : ℕ+) : SL(2,ℤ) →* (principalFixed m ≃+* principalFixed m) where
  toFun g := {
    toFun x := ⟨modularGroupAction g x.val, modularSlash_mem_principalFixed _ x.property⟩
    invFun x := ⟨modularGroupAction g⁻¹ x.val, modularSlash_mem_principalFixed _ x.property⟩
    left_inv x := by
      apply Subtype.ext
      change (modularGroupAction g⁻¹ * modularGroupAction g) x.val = x.val
      rw [← map_mul,inv_mul_cancel,map_one]; rfl
    right_inv x := by
      apply Subtype.ext
      change (modularGroupAction g * modularGroupAction g⁻¹) x.val = x.val
      rw [← map_mul,mul_inv_cancel,map_one]; rfl
    map_add' _ _ := Subtype.ext (map_add _ _ _)
    map_mul' _ _ := Subtype.ext (map_mul _ _ _) }
  map_one' := RingEquiv.ext fun x ↦ Subtype.ext (RingEquiv.congr_fun (map_one modularGroupAction) x.val)
  map_mul' g h := RingEquiv.ext fun x ↦ Subtype.ext (RingEquiv.congr_fun (map_mul modularGroupAction g h) x.val)

theorem principalAction_eq_of_reduce {m : ℕ+} {g h : SL(2,ℤ)} (rel : reduceSL m g = reduceSL m h) :
    principalAction m g = principalAction m h := by
  apply RingEquiv.ext
  intro x
  apply Subtype.ext
  apply modularSlash_eq_of_coset x.property
  exact (matrix_class_iff m _ _).mpr (by simp only [map_inv,rel])

instance principalAction_finite (m : ℕ+) : Finite (principalAction m).range := by
  let : NeZero (m : ℕ) := ⟨m.property.ne'⟩
  have incl : Gamma m ≤ (principalAction m).ker := by
    intro g hg
    change principalAction m g = 1
    rw [← map_one (principalAction m)]
    exact principalAction_eq_of_reduce (by rw [map_one]; exact hg)
  let := Subgroup.finiteIndex_of_le incl
  exact Finite.of_equiv (SL(2,ℤ) ⧸ (principalAction m).ker)
    (QuotientGroup.quotientKerEquivRange (principalAction m)).toEquiv

private theorem fixed_layer_in_orbit (m : ℕ+) (x : principalFixed m)
    (h : ∀ g, principalAction m g x = x) : x.val.val ∈ orbitTower := by
  apply levelOne_le_orbit
  refine ⟨x.val,?_,rfl⟩
  intro g _
  have eqn : modularSlash (g⁻¹)⁻¹ x.val = x.val := congrArg Subtype.val (h g⁻¹)
  rwa [inv_inv] at eqn

private theorem aut_over_orbit_is_modular (m : ℕ+) (e : principalFixed m ≃+* principalFixed m)
    (fixes : ∀ x : principalFixed m, x.val.val ∈ orbitTower → e x = x) :
    ∃ g, principalAction m g = e := by
  let G := (principalAction m).range
  let L := principalFixed m
  let E := FixedPoints.subfield G L
  let φ : L ≃ₐ[E] L := AlgEquiv.ofCommutes e (by
    intro x
    exact fixes x.val (fixed_layer_in_orbit m x.val (fun g ↦ x.property ⟨principalAction m g,⟨g,rfl⟩⟩)))
  obtain ⟨g,eqn⟩ := FixedPoints.toAlgAut_surjective G L φ
  obtain ⟨w,ew⟩ := g.property
  exact ⟨w, ew.trans (congrArg AlgEquiv.toRingEquiv eqn)⟩

private theorem jOrbit_in_principal (m : ℕ+) (g : SL(2,ℤ)) :
    modularGroupAction g (dilatedJGenerator m m.property).value ∈ principalFixed m := by
  apply modularSlash_mem_principalFixed
  intro h hh
  exact (dilatedJ_fixed_iff m.property h).mpr (Gamma_le_Gamma0 _ hh)

private theorem scalar_commutes {m : ℕ+} {s : SL(2,ℤ)} (core : s ∈ (Gamma0 m).normalCore) (g : SL(2,ℤ)) :
    Commute (principalAction m s) (principalAction m g) := by
  change principalAction m s * principalAction m g = principalAction m g * principalAction m s
  rw [← map_mul, ← map_mul]
  apply principalAction_eq_of_reduce
  rw [map_mul,map_mul]
  have ⟨b,c,d⟩ := gammaZeroCore_entries core
  have sc : (reduceSL m s).val = (s 0 0 : ZMod m) • (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reduceSL, b,c,d]
  apply Subtype.ext
  change (reduceSL m s).val * _ = _ * (reduceSL m s).val
  rw [sc, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- An automorphism of the full principal layer fixing the projective orbit field
acts centrally. This includes all simultaneous local sign choices at mixed level. -/
theorem principal_aut_central_of_fixed_orbit (m : ℕ+) (e : principalFixed m ≃+* principalFixed m)
    (fixes : ∀ x : principalFixed m, x.val.val ∈ orbitTower → e x = x) (g : SL(2,ℤ)) :
    Commute e (principalAction m g) := by
  obtain ⟨s,rfl⟩ := aut_over_orbit_is_modular m e fixes
  apply scalar_commutes
  intro t
  let j := (dilatedJGenerator m m.property).value
  let x : principalFixed m := ⟨modularGroupAction t⁻¹ j,jOrbit_in_principal m _⟩
  have eqn : modularGroupAction s (modularGroupAction t⁻¹ j) = modularGroupAction t⁻¹ j :=
    congrArg Subtype.val (fixes x (orbit_action_mem m.property t⁻¹))
  have e : modularGroupAction (t*s*t⁻¹) j = j := by
    rw [map_mul,map_mul]
    change modularGroupAction t (modularGroupAction s (modularGroupAction t⁻¹ j)) = j
    rw [eqn]
    change (modularGroupAction t * modularGroupAction t⁻¹) j = j
    rw [← map_mul,mul_inv_cancel,map_one]; rfl
  exact (Gamma0 m).inv_mem_iff.mp ((dilatedJ_fixed_iff m.property _).mp e)

/-- A modified modular action on a full principal layer agrees everywhere once
it agrees on the projective orbit and on the unit translation. -/
theorem principal_action_rigidity (m : ℕ+) (τ : SL(2,ℤ) →* (principalFixed m ≃+* principalFixed m))
    (translation : τ T = principalAction m T)
    (orbit : ∀ g (x : principalFixed m), x.val.val ∈ orbitTower → τ g x = principalAction m g x) :
    τ = principalAction m := by
  apply modular_actions_eq_of_central_error _ _ translation
  intro g h
  apply principal_aut_central_of_fixed_orbit
  intro x hx
  let y := principalAction m g⁻¹ x
  have hy : y.val.val ∈ orbitTower := orbitTower_modular _ ⟨x.val.val,hx⟩
  change τ g ((principalAction m g)⁻¹ x) = x
  rw [← map_inv]
  exact (orbit g y hy).trans (by
    change (principalAction m g * principalAction m g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]; rfl)

end OggCES.J0.CongruenceFourier
