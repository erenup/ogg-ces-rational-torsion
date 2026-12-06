module
public import OggCES.FiniteStableFieldAction
public import OggCES.SupportedFiniteCover

/-! Realization of the geometric Galois group on the actual finite field
of generators, together with arithmetic stability of its fixed field. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function Matrix CongruenceSubgroup
open scoped MatrixGroups

private theorem swapped {m : ℕ} {d : (ZMod m)ˣ} {h g : SL(2,ℤ)}
    (rel : determinantConjugate d⁻¹ g h) : determinantConjugate d h g := by
  obtain ⟨a,b,c,e⟩ := rel
  exact ⟨a.symm,by rw [← b,← mul_assoc]; simp,by rw [c,← mul_assoc]; simp,e.symm⟩

theorem orbitGalois_gamma_fixed {M : ℕ} (hm : 0 < M) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {x : orbitTower} (hx : orbitIntoTower x ∈ slashFixed (Gamma0 M)) :
    orbitIntoTower (orbitGalois σ x) ∈ slashFixed (Gamma0 M) := by
  obtain ⟨n,hn⟩ := exists_principal_fixed (orbitIntoTower (orbitGalois σ x))
  let m : ℕ+ := ⟨M*(n:ℕ),Nat.mul_pos hm n.property⟩
  have fix : orbitIntoTower (orbitGalois σ x) ∈ principalFixed m :=
    principalFixed_le (dvd_mul_left (n:ℕ) M) hn
  let d := levelDeterminant m σ
  intro g hg
  obtain ⟨h,rel⟩ := exists_determinant_lift m.property.ne' d⁻¹ g
  have rev := swapped rel
  have hh : h ∈ Gamma0 M := by
    apply Gamma0_mem.mpr
    let c := ZMod.castHom (dvd_mul_right M (n:ℕ)) (ZMod M)
    have eqn := congrArg c rev.2.2.1
    simpa [c,Gamma0_mem.mp hg] using eqn
  have left : orbitRightSlash h x = x := orbitIntoTower.injective ((orbitRightSlash_inclusion h x).trans (hx h hh))
  have eqn := orbit_reciprocity_at_level (m := m) σ h g rev x fix
  rw [left] at eqn
  exact (orbitRightSlash_inclusion g _).symm.trans (congrArg orbitIntoTower eqn.symm)

namespace FiniteArithmeticSupport
variable (S : FiniteArithmeticSupport) (M : ℕ)

abbrev geom := orbitGeometric.comp (Gamma0 M).subtype

theorem geom_stable (g : Gamma0 M) : Set.MapsTo (geom M g) S.points S.points := S.geo g.val

abbrev E := FiniteStableField.fixed (geom M) (S.geom_stable M)
abbrev quotient := FiniteStableField.quotient (geom M) (S.geom_stable M)

theorem surjective_quotient : Surjective (S.quotient M) :=
  FiniteStableField.quotient_surjective _ _ S.finite

theorem geometric_galois : FiniteDimensional (S.E M) S.field ∧ IsGalois (S.E M) S.field :=
  FiniteStableField.finite_galois _ _ S.finite

theorem quotient_apply (g : Gamma0 M) (x : S.field) :
    (S.quotient M g x).val = orbitGeometric g.val x.val := rfl

theorem mem_E_iff (x : S.field) : x ∈ S.E M ↔ orbitIntoTower x.val ∈ slashFixed (Gamma0 M) := by
  constructor
  · intro hx g hg
    let t : Gamma0 M := ⟨g⁻¹,(Gamma0 M).inv_mem hg⟩
    let q := FiniteStableField.action (geom M) (S.geom_stable M)
    let u : q.range := ⟨q t,⟨t,rfl⟩⟩
    have he : u.val x = x := hx u
    have h := congrArg (fun y : S.field ↦ orbitIntoTower y.val) he
    change orbitIntoTower (orbitGeometric g⁻¹ x.val) = _ at h
    rw [orbitGeometric_inclusion] at h
    simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using h
  · intro hx u
    obtain ⟨g,h⟩ := u.property
    change u.val x = x
    rw [← h]
    apply Subtype.ext
    apply orbitIntoTower.injective
    change orbitIntoTower (orbitGeometric g.val x.val) = _
    rw [orbitGeometric_inclusion]
    exact hx g.val⁻¹ ((Gamma0 M).inv_mem g.property)

abbrev absolute := FiniteStableField.action orbitGaloisAction S.arith

theorem E_stable (hm : 0 < M) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    Set.MapsTo (S.absolute σ) (S.E M) (S.E M) :=
  fun _ h ↦ (S.mem_E_iff M _).2 (orbitGalois_gamma_fixed hm σ ((S.mem_E_iff M _).1 h))

end FiniteArithmeticSupport
end OggCES.J0.CongruenceFourier
