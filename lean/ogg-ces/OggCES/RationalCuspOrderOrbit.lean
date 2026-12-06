import OggCES.FullTowerReciprocity
import OggCES.GammaZeroRationalFixed
import OggCES.GammaZeroCusps
import OggCES.CyclotomicAction

/-! The rational Puiseux order of the actual Fourier function is invariant
under the cyclotomic cusp action and consequently depends only on the
denominator of the cusp. -/

section
noncomputable section
namespace OggCES.J0.RationalUnit
open Function ModularGroup CongruenceSubgroup CongruenceFourier IntegralFourier
  IsCyclotomicExtension
open scoped MatrixGroups

theorem determinant_surjective (n : ℕ+) : Surjective (levelDeterminant n) := by
  intro d
  let m := (n:ℕ)
  have hm : 0 < m := n.property
  let E := CyclotomicField m ℚ
  let _ : NeZero (m:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  let _ : IsCyclotomicExtension {m} ℚ E := CyclotomicField.isCyclotomicExtension m ℚ
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : Normal ℚ algebraicConstants := IsAlgClosure.normal _ _
  let _ : IsAlgClosed algebraicConstants := IsAlgClosure.isAlgClosed ℚ
  let i : E →ₐ[ℚ] algebraicConstants := IsAlgClosed.lift
  let _ : Algebra E algebraicConstants := i.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ E algebraicConstants := IsScalarTower.of_algebraMap_eq fun q ↦ (i.commutes q).symm
  let χ := (autEquivPow E (Polynomial.cyclotomic.irreducible_rat hm)).symm d
  let σ := χ.liftNormal algebraicConstants
  let j := algebraMap E algebraicConstants
  have action (ζ : algebraicConstants) (hz : ζ^m=1) : σ ζ = ζ^d.val.val := by
    obtain ⟨k,_,rfl⟩ := ((zeta_spec m ℚ E).map_of_injective j.injective).eq_pow_of_pow_eq_one hz
    have e : σ (j (zeta m ℚ E)) = j (zeta m ℚ E)^d.val.val := by
      change χ.liftNormal _ (algebraMap E _ _) = _
      have hpow : (zeta_spec m ℚ E).autToPow ℚ χ = d :=
        (autEquivPow E (Polynomial.cyclotomic.irreducible_rat hm)).apply_symm_apply _
      have hzeta := (zeta_spec m ℚ E).autToPow_spec ℚ χ
      rw [hpow] at hzeta
      rw [AlgEquiv.liftNormal_commutes, ← hzeta, map_pow]
    rw [map_pow,e,pow_right_comm]
  refine ⟨σ,?_⟩
  apply Units.ext
  apply ZMod.val_injective
  apply (algebraicPhase_primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact ((algebraicPhase_primitive n).autToPow_spec ℚ σ).trans (action _ (algebraicPhase_primitive n).pow_eq_one)

private theorem order_eq_of_coeffs {a b : PuiseuxAmbient} (h : ∀ q, a.coeff q=0 ↔ b.coeff q=0) :
    a.order=b.order := by
  by_cases z : a=0
  · have w : b=0 := HahnSeries.ext (funext fun q ↦ (h q).mp (by simp [z]))
    rw [z,w]
  have nz : b≠0 := by intro w; exact z (HahnSeries.ext (funext fun q ↦ (h q).mpr (by simp [w])))
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    exact fun e ↦ (mt HahnSeries.coeff_order_eq_zero.mp nz) ((h _).mp e)
  · apply HahnSeries.order_le_of_coeff_ne_zero
    exact fun e ↦ (mt HahnSeries.coeff_order_eq_zero.mp z) ((h _).mpr e)

private theorem order_parabolic (s : ℤ) (x : tower) :
    (modularSlash (T^s) x).val.order=x.val.order := by
  rw [modularSlash_parabolic]
  apply order_eq_of_coeffs
  intro q
  change (twist (integralCharacter s).val x.val).coeff q=0 ↔ _
  simp [twist_coeff]

private theorem order_galois (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : tower) :
    (towerGalois σ x).val.order=x.val.order := by
  apply order_eq_of_coeffs
  intro q
  change (towerCoefficient (towerGalois σ x) q).val = 0 ↔ (towerCoefficient x q).val=0
  rw [towerGalois_coeff]
  exact ⟨fun h ↦ congrArg Subtype.val ((map_eq_zero σ).mp (Subtype.ext h)),
    fun h ↦ congrArg Subtype.val ((map_eq_zero σ).mpr (Subtype.ext h))⟩

def cuspOrder {N : ℕ} (f : jField N) (g : SL(2,ℤ)) : ℚ :=
  (modularSlash g (rationalFixedEmbedding N f).val).val.order

theorem cuspOrder_congr {N : ℕ} [NeZero N] (f : jField N) {g h : SL(2,ℤ)}
    (same : gammaZeroCusp N g=gammaZeroCusp N h) : cuspOrder f g=cuspOrder f h := by
  obtain ⟨k,hk⟩ := (gammaZeroCusp_eq_iff_translation g h).mp same
  let x := (rationalFixedEmbedding N f).val
  have eqn := (rationalFixedEmbedding N f).property (g*T^k*h⁻¹) hk
  have ssh : modularSlash (g*T^k) x=modularSlash h x := by
    rw [show g*T^k=(g*T^k*h⁻¹)*h by group,modularSlash_mul,eqn]
  exact (order_parabolic k (modularSlash g x)).symm.trans
    (congrArg (fun y : tower ↦ y.val.order) ((modularSlash_mul g (T^k) x).symm.trans ssh))

theorem cuspOrder_cyclotomic {N : ℕ} [NeZero N] (f : jField N) (u : (ZMod N)ˣ) {g h : SL(2,ℤ)}
    (same : gammaZeroCusp N h=cyclotomicCusp u (gammaZeroCusp N g)) : cuspOrder f h=cuspOrder f g := by
  let n : ℕ+ := ⟨N,NeZero.pos N⟩
  let x := (rationalFixedEmbedding N f).val
  obtain ⟨s,a,ha,ea⟩ := exists_denominator_representative (N:=N) g
  obtain ⟨σ,es⟩ := determinant_surjective n u
  obtain ⟨b,rel⟩ := exists_determinant_lift (NeZero.ne N) u a
  have eC : (b 1 0 : ZMod N)=u⁻¹.val*s.val := by
    have ec : (a 1 0 : ZMod N)=(s.val : ZMod N) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ZMod N)) ha
    rw [← ec,rel.2.2.1,← mul_assoc]; simp
  have eT : (b 0 0 : ZMod ((N/s.val).gcd s.val))=(a 0 0 : ZMod ((N/s.val).gcd s.val)) := by
    let hd := (Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)
    simpa only [map_intCast] using congrArg (ZMod.castHom hd (ZMod ((N/s.val).gcd s.val))) rel.1.symm
  have cb := cusp_of_scaled_first_column s a b u⁻¹ 1 ha eC (by simpa using eT)
  have hb : gammaZeroCusp N h=gammaZeroCusp N b := by simpa only [inv_inv,mul_one,← ea,← same] using cb.symm
  have hx : x ∈ principalFixed n := fun v hv ↦ (rationalFixedEmbedding N f).property v (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hv).2.2.1)
  have fix : towerGalois σ x=x := by
    apply Subtype.ext
    exact (gammaZero_rational_fixed n.property x).mpr ⟨f,rfl⟩ |>.2 σ
  have dr := full_reciprocity_at_level (m:=n) σ (es ▸ rel) hx
  rw [fix] at dr
  exact (cuspOrder_congr f hb).trans <| ((congrArg (fun y : tower ↦ y.val.order) dr.symm).trans
    (order_galois σ _)).trans (cuspOrder_congr f ea).symm

theorem cuspOrder_denominator {N : ℕ} [NeZero N] (f : jField N) {g h : SL(2,ℤ)}
    (eqn : cuspLevelDivisor N (NeZero.pos N) g=cuspLevelDivisor N (NeZero.pos N) h) :
    cuspOrder f g=cuspOrder f h := by
  obtain ⟨u,eu⟩ := (exists_cyclotomicCusp_eq_iff (gammaZeroCusp N h) (gammaZeroCusp N g)).mpr
    (by simpa only [orbitDenominator_matrix] using eqn.symm)
  exact cuspOrder_cyclotomic f u eu.symm

end OggCES.J0.RationalUnit
