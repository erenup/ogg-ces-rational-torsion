import OggCES.DyadicKummerAlgebra
import OggCES.DyadicEtaleTrace

/-! # Étale quadratic extensions at the dyadic vertical prime -/

noncomputable section
namespace OggCES.DyadicEtale

open scoped IntermediateField

private theorem one_sub_four_unit {R : Type*} [CommRing R] [IsLocalRing R]
    (h2 : ¬ IsUnit (2 : R)) (d : R) : IsUnit (1 - 4*d) :=
  IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (fun h ↦
    h2 (isUnit_of_dvd_unit (show (2 : R) ∣ 4*d from ⟨2*d, by ring⟩) h))

/-- An étale quadratic extension of the fraction field has a radicand
congruent to one modulo four after multiplying by a field square. No
valuation condition on the original radicand is required. -/
theorem fraction_square_class_of_etale (R K L : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (h2 : ¬ IsUnit (2 : R)) (u : Kˣ) (z : L) (hzk : z^2 = algebraMap K L (u : K))
    (gen : K⟮z⟯ = ⊤) [Algebra.Etale R (integralClosure R L)] :
    ∃ s : Kˣ, ∃ w : R, (u : K) = (s : K)^2 * algebraMap R K (1+4*w) := by
  let k := algebraMap R K
  let j := algebraMap K L
  by_cases scalar : ∃ r : K, j r = z
  · obtain ⟨r, hr⟩ := scalar
    have hru : r^2 = (u : K) := j.injective (by rw [map_pow, hr, ← hzk])
    have hrn : r ≠ 0 := fun h ↦ u.ne_zero (by simpa only [h, zero_pow (by decide : 2 ≠ 0)] using hru.symm)
    refine ⟨Units.mk0 r hrn, 0, ?_⟩
    simpa only [Units.val_mk0, mul_zero, add_zero, map_one, mul_one] using hru.symm
  obtain ⟨b, b0, b1⟩ := sqrt_basis z hzk scalar gen
  let : FiniteDimensional K L := Module.Finite.of_basis b
  let S := integralClosure R L
  let : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  let : Module.Finite R S := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  let : Module.Free R S := Module.free_of_flat_of_isLocalRing
  have rK : Module.finrank K L = 2 := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  have rS : Module.finrank R S = 2 := (IsFractionRing.finrank_eq R K S L).symm.trans rK
  obtain ⟨x, hx⟩ := exists_trace_one R S rS
  obtain ⟨d, heq⟩ := trace_one_equation R S rS x hx
  have noScalar : ¬ ∃ a : K, j a = (x : L) := by
    rintro ⟨a, ha⟩
    have haInt : IsIntegral R a := (isIntegral_algebraMap_iff (R := R) j.injective).mp (ha ▸ x.property)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral haInt
    have hv : algebraMap R S r = x := by
      apply Subtype.ext
      change algebraMap R L r = (x : L)
      rw [IsScalarTower.algebraMap_apply R K L, hr]
      exact ha
    have hru : (2 : R)*r = 1 := by
      rw [← hv, Algebra.trace_algebraMap, rS] at hx
      simpa only [Nat.cast_ofNat, nsmul_eq_mul] using hx
    exact h2 (isUnit_of_dvd_one ⟨r, hru.symm⟩)
  let a := b.repr (x : L) 0
  let t := b.repr (x : L) 1
  have he : (x : L) = j a + j t*z := by
    conv_lhs => rw [← b.sum_repr (x : L)]
    simp only [Fin.sum_univ_two, b0, b1, Algebra.smul_def, mul_one]
    rfl
  have htn : t ≠ 0 := fun ht ↦ noScalar ⟨a, by simpa only [ht, map_zero, zero_mul, add_zero] using he.symm⟩
  have heqL : (x : L)^2 - (x : L) + j (k d) = 0 := by
    change (x : L)^2 - (x : L) + algebraMap K L (algebraMap R K d) = 0
    rw [← IsScalarTower.algebraMap_apply R K L]
    exact congrArg (fun v : S ↦ (v : L)) heq
  rw [he] at heqL
  let aa := a^2+t^2*(u : K)-a+k d
  let bb := (2*a-1)*t
  have pair : j aa + j bb*z = 0 := by
    dsimp only [aa, bb]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    linear_combination heqL - (j t)^2*hzk
  have basisEq : ![(1 : L),z] = ⇑b := by
    funext i
    fin_cases i
    · exact b0.symm
    · exact b1.symm
  have li : LinearIndependent K ![(1 : L), z] := basisEq ▸ b.linearIndependent
  obtain ⟨haa, hbb⟩ := LinearIndependent.pair_iff.mp li aa bb
    (by simpa only [Algebra.smul_def, mul_one] using pair)
  have ha : 2*a-1 = 0 := (mul_eq_zero.mp hbb).resolve_right htn
  have hdisc : (2*t)^2*(u : K) = 1-4*k d := by
    dsimp only [aa] at haa
    linear_combination 4 * haa - (2*a-1)*ha
  have hunit := one_sub_four_unit h2 d
  have huK : IsUnit (1-4*k d) := by
    simpa only [map_sub, map_one, map_mul, map_ofNat] using hunit.map k
  have htnz : 2*t ≠ 0 := by
    intro h
    exact huK.ne_zero (by simpa only [h, zero_pow (by decide : 2 ≠ 0), zero_mul] using hdisc.symm)
  let v := Units.mk0 (2*t) htnz
  refine ⟨v⁻¹, -d, ?_⟩
  calc
    (u : K) = (↑v⁻¹ : K)^2 * ((v : K)^2 * (u : K)) := by
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    _ = _ := by
      change (↑v⁻¹ : K)^2 * ((2*t)^2 * (u : K)) = _
      rw [hdisc, map_add, map_one, map_mul, map_ofNat, map_neg]
      ring

/-- Lemma L1 of the manuscript. Here z generates the field K(√u). The
residue field may be imperfect and the integral closure may be semilocal. -/
theorem square_class_of_etale_integral_closure (R K L : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (h2 : ¬ IsUnit (2 : R)) (u : Rˣ) (z : L) (hz : z^2 = algebraMap R L (u : R))
    (gen : K⟮z⟯ = ⊤) [Algebra.Etale R (integralClosure R L)] :
    ∃ s : Rˣ, ∃ w : R, (u : R) = (s : R)^2 * (1+4*w) := by
  let k := algebraMap R K
  let uk := Units.map k.toMonoidHom u
  have hzk : z^2 = algebraMap K L (uk : K) :=
    hz.trans (IsScalarTower.algebraMap_apply R K L (u : R))
  obtain ⟨s, w, hs⟩ := fraction_square_class_of_etale R K L h2 uk z hzk gen
  change k (u : R) = (s : K)^2 * k (1+4*w) at hs
  have hw : IsUnit (1+4*w) := by simpa using one_sub_four_unit h2 (-w)
  obtain ⟨v, hv⟩ := hw
  have eqn : k (u : R) = (s : K)^2 * k (v : R) := by rw [hv]; exact hs
  have hsq : (s : K)^2 = k (↑(u/v) : R) := by
    apply mul_right_cancel₀ (v.isUnit.map k).ne_zero
    rw [← eqn, ← map_mul, ← Units.val_mul, div_mul_cancel]
  obtain ⟨t, ht⟩ := integral_unit_of_square R K s (u/v) hsq
  refine ⟨t, w, IsFractionRing.injective R K ?_⟩
  rw [map_mul, map_pow, ht]
  exact hs

end OggCES.DyadicEtale
