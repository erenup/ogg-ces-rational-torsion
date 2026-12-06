module
public import OggCES.SupportedArithmeticQuotient
public import OggCES.SupportedDescent

/-! Concrete geometric descent of the power class at a supported prime. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup KummerGalois
open scoped MatrixGroups
namespace FiniteArithmeticSupport
variable (S : FiniteArithmeticSupport)

theorem common_level (D : ℕ+) : ∃ m : ℕ+, (D:ℕ) ∣ (m:ℕ) ∧
    ∀ z : S.field, orbitIntoTower z.val ∈ principalFixed m := by
  classical
  let _ : Fintype S.points := S.finite.fintype
  let w (x : S.points) := (exists_principal_fixed (orbitIntoTower x.val)).choose
  let m : ℕ+ := D * ∏ x, w x
  have d : (D:ℕ) ∣ (m:ℕ) := dvd_mul_right _ _
  refine ⟨m,d,?_⟩
  have contains : S.field ≤ (principalFixed m).comap orbitIntoTower := by
    apply Subfield.closure_le.mpr
    intro x hx
    let y : S.points := ⟨x,hx⟩
    have h : (w y:ℕ) ∣ (∏ t, w t : ℕ+) := by
      obtain ⟨v,hv⟩ := Finset.dvd_prod_of_mem w (Finset.mem_univ y)
      exact ⟨v,congrArg PNat.val hv⟩
    exact principalFixed_le (h.trans (dvd_mul_left _ _)) (exists_principal_fixed (orbitIntoTower x)).choose_spec
  exact fun z ↦ contains z.property

abbrev fullGeo := FiniteStableField.action orbitGeometric S.geo

private def powerStabilizer (n : ℕ) (x : S.fieldˣ) : Subgroup SL(2,ℤ) where
  carrier := {g | ∃ b : S.fieldˣ, Units.map (S.fullGeo g).toMonoidHom x = x*b^n}
  one_mem' := ⟨1,by rw [map_one,one_pow,mul_one]; rfl⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨b,eb⟩ := hg
    obtain ⟨c,ec⟩ := hh
    refine ⟨b*Units.map (S.fullGeo g).toMonoidHom c,?_⟩
    change Units.map (S.fullGeo (g*h)).toMonoidHom x = _
    rw [map_mul]
    change Units.map (S.fullGeo g).toMonoidHom (Units.map (S.fullGeo h).toMonoidHom x) = _
    rw [ec,map_mul,map_pow,eb,mul_pow,mul_assoc]
  inv_mem' {g} hg := by
    obtain ⟨b,eb⟩ := hg
    let f := Units.map (S.fullGeo g⁻¹).toMonoidHom
    refine ⟨(f b)⁻¹,?_⟩
    have e := congrArg f eb
    have z : f (Units.map (S.fullGeo g).toMonoidHom x) = x := by
      apply Units.ext
      change (S.fullGeo g⁻¹ * S.fullGeo g) x.val = x.val
      rw [← map_mul,inv_mul_cancel,map_one]; rfl
    rw [z,map_mul,map_pow] at e
    change f x = x * (f b)⁻¹^n
    conv_rhs => rw [e,inv_pow,mul_assoc,mul_inv_cancel,mul_one]

theorem invariant_ratios {M r n : ℕ} (hr : r.Prime) (x : S.fieldˣ)
    (fixed : ∀ g ∈ descentSubgroup M r, orbitGeometric g x.val.val = x.val.val)
    (trans : ∃ b : S.fieldˣ, Units.map (S.fullGeo ModularGroup.T).toMonoidHom x = x*b^n) :
    ∀ g : S.field ≃ₐ[S.E M] S.field, ∃ b : S.fieldˣ, Units.map g.toMonoidHom x / x = b^n := by
  have all : Gamma0 M ≤ S.powerStabilizer n x := by
    rw [← gamma0_generated_by_translation M r hr,Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact trans
    · refine ⟨1,?_⟩
      rw [one_pow,mul_one]
      exact Units.ext (Subtype.ext (fixed g hg))
  intro g
  obtain ⟨q,rfl⟩ := S.surjective_quotient M g
  obtain ⟨b,eb⟩ := all q.property
  refine ⟨b,?_⟩
  change Units.map (S.fullGeo q.val).toMonoidHom x / x = _
  rw [eb,mul_div_cancel_left]

theorem real_geometric_factor {M ℓ r : ℕ} (hm : 0 < M) (hp : ℓ.Prime) (large : 5 ≤ ℓ) (hr : r.Prime)
    (x : S.fieldˣ) (fix : ∀ g ∈ descentSubgroup M r, orbitGeometric g x.val.val = x.val.val)
    (arith : ∀ σ, orbitGalois σ x.val.val = x.val.val)
    (trans : ∃ b : S.fieldˣ, Units.map (S.fullGeo ModularGroup.T).toMonoidHom x = x*b^ℓ) :
    ∃ v : (S.E M)ˣ, ∃ y : S.fieldˣ, x = Units.map (algebraMap (S.E M) S.field).toMonoidHom v * y^ℓ := by
  let _ := (S.geometric_galois M).1
  let _ := (S.geometric_galois M).2
  obtain ⟨m,dm,level⟩ := S.common_level ⟨M*ℓ,Nat.mul_pos hm hp.pos⟩
  obtain ⟨σ,_,t,_,_,cycl,_,_,cov⟩ := exists_inner_fourth_power m
    ((dvd_mul_right M ℓ).trans dm) hp large ((dvd_mul_left ℓ M).trans dm)
  let τ := Units.mapEquiv (S.absolute σ).toMulEquiv
  let π := S.quotient M
  apply large_prime_class_descends hp large τ (π t⁻¹) ?_ ?_ ?_ x (S.invariant_ratios hr x fix trans)
  · refine ⟨1,?_⟩
    have eqn : τ x = x := Units.ext (Subtype.ext (arith σ))
    rw [eqn,div_self',one_pow]
  · intro g z
    obtain ⟨q,rfl⟩ := S.surjective_quotient M g
    rw [← map_inv,← map_mul,← map_mul]
    apply Units.ext
    apply Subtype.ext
    change orbitGalois σ (orbitRightSlash q.val⁻¹ z.val.val) =
      orbitRightSlash ((t⁻¹*q*(t⁻¹)⁻¹).val)⁻¹ (orbitGalois σ z.val.val)
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc] using
      (cov q.val⁻¹).2 z.val.val (level (S.absolute σ z.val))
  · intro g ζ hz
    obtain ⟨q,rfl⟩ := S.surjective_quotient M g
    apply Units.ext
    apply Subtype.ext
    apply orbitIntoTower.injective
    change orbitIntoTower (orbitRightSlash q.val⁻¹ ζ.val.val) = _
    rw [orbitRightSlash_inclusion]
    apply rootOfUnity_fixed hp.pos _ _ trivial
    have e : ζ.val.val^ℓ=1 := congrArg (fun a : S.fieldˣ ↦ a.val.val) hz
    rw [← map_pow,e,map_one]
  · intro z hz
    apply Units.ext
    apply Subtype.ext
    exact orbitGalois_rootOfUnity hp.pos σ cycl (congrArg (fun a : S.fieldˣ ↦ a.val.val) hz)

end FiniteArithmeticSupport
end OggCES.J0.CongruenceFourier
