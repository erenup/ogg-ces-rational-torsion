import OggCES.DyadicBinarySubgroups
import OggCES.DyadicQuaternionSplitting
import OggCES.DyadicCocycleTransfer
import OggCES.DyadicCohomologyCoefficients

/-! # Vanishing of the local dyadic Schur multiplier

At every odd prime power all factor sets of SL₂ with coefficients in the
two-primary complex roots of unity admit primitives. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open scoped MatrixGroups

theorem FactorSet.primitive_of_equiv {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (ω : FactorSet G A) (E : H ≃* G) (split : ∃ t, (ω.pull E.toMonoidHom).IsPrimitive t) :
    ∃ t, ω.IsPrimitive t := by
  obtain ⟨t,ht⟩ := split
  refine ⟨fun g ↦ t (E.symm g),fun g h ↦ ?_⟩
  have eqn := ht (E.symm g) (E.symm h)
  change _ = t (E.symm g*E.symm h)*ω.value (E (E.symm g)) (E (E.symm h)) at eqn
  simpa only [map_mul,E.apply_symm_apply] using eqn

theorem local_factor_set_is_primitive {r e : ℕ} [Fact r.Prime] (odd : Odd r) (he : 0<e)
    (ω : FactorSet SL(2,ZMod (r^e)) Mu) : ∃ t, ω.IsPrimitive t := by
  let _ : NeZero (r^e) := ⟨pow_ne_zero _ (Fact.out : r.Prime).ne_zero⟩
  let S : Sylow 2 SL(2,ZMod (r^e)) := Classical.choice inferInstance
  apply ω.primitive_of_sylow_two mu_is_two_group S
  let η := ω.pull S.toSubgroup.subtype
  rcases binary_subgroup_cyclic_or_quaternion odd S.isPGroup'
    ((slResidue he).comp S.toSubgroup.subtype) (slResidue_injective_on_two_subgroup he odd _ S.isPGroup') with cyc | quat
  · exact η.primitive_of_cyclic mu_has_roots
  · obtain ⟨n,pos,⟨E⟩⟩ := quat
    let _ : NeZero (2*n) := ⟨by positivity⟩
    exact η.primitive_of_equiv E ((η.pull E.toMonoidHom).primitive_quaternion (fun c ↦ mu_has_roots c 2 (by decide)))

end OggCES.J0.DyadicCohomology

