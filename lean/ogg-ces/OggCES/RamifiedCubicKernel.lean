import OggCES.CubicParabolicMultipliers
import OggCES.CubicRationalDescent

/-! # Rational ternary kernel for levels exactly divisible by three -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier ModularGroup
open scoped MatrixGroups

/-- Two correction factors with prescribed parabolic values remove the
entire cubic character, and the resulting equality descends rationally. -/
theorem factor_of_parabolic_values {N : ℕ} (pos : 0 < N) (three : 3 ∣ N)
    {f p q : jField N} {x a b : tower} (nx : x ≠ 0) (na : a ≠ 0) (nb : b ≠ 0)
    (fx : x^3 = fieldEmbedding N f) (ap : a^3 = fieldEmbedding N p)
    (bq : b^3 = fieldEmbedding N q) {u v w z : MuThree}
    (aT : modularSlash T a = towerScalar u*a) (bT : modularSlash T b = towerScalar v*b)
    (aL : modularSlash (lowerGenerator N).val a = towerScalar w*a)
    (bL : modularSlash (lowerGenerator N).val b = towerScalar z*b)
    (span : ∀ U V : MuThree, ∃ i k : ZMod 3, U = u^i.val*v^k.val ∧ V = w^i.val*z^k.val) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*p^i.val*q^k.val*h^3 := by
  obtain ⟨χ,_,_,_,law⟩ := cubic_tower_character x nx f fx
  obtain ⟨i,k,hT,hL⟩ := span (χ (translation N)) (χ (lowerGenerator N))
  have fixed := fixed_of_parabolics pos three
    (div_ne_zero nx (mul_ne_zero (pow_ne_zero _ na) (pow_ne_zero _ nb)))
    (corrected_cube fx ap bq i.val k.val)
    (fixed_corrected_at (law (translation N)) aT bT hT)
    (fixed_corrected_at (law (lowerGenerator N)) aL bL hL)
  exact ⟨i,k,factor_of_corrected_fixed pos nx na nb fx ap bq _ _ fixed⟩

private theorem val_cast_power (u : MuThree) (i : ZMod 3) : exponent (u^i.val) = i * exponent u := by
  rw [exponent_nat_power,ZMod.natCast_zmod_val]

private theorem parabolic_basis_single {m : ℕ} (cop : ¬3 ∣ m) (U V : MuThree) :
    ∃ i k : ZMod 3, U = thetaB (translation 3)^i.val*thetaTwo T^k.val ∧
      V = (thetaB (lowerGenerator 3)^m)^i.val*(1:MuThree)^k.val := by
  have nm : (m : ZMod 3) ≠ 0 := fun h ↦ cop ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let i := -(exponent V)/(m:ZMod 3)
  let k := -(exponent U)-i
  have coef : i*(m:ZMod 3) = -exponent V := div_mul_cancel₀ _ nm
  refine ⟨i,k,exponent_injective ?_,exponent_injective ?_⟩
  · rw [exponent_product,val_cast_power,val_cast_power,thetaB_T_exponent,thetaTwo_T_exponent]
    dsimp only [k]
    ring
  · rw [one_pow,mul_one,val_cast_power,exponent_nat_power,thetaB_lower_exponent]
    linear_combination coef

/-- The kernel lemma with the eta quotient and j when 3 exactly divides N. -/
theorem ramified_cubic_kernel {N : ℕ} (pos : 0 < N) (three : 3 ∣ N) (depth : ¬9 ∣ N)
    {x : tower} (nx : x ≠ 0) (f : jField N) (fx : x^3 = fieldEmbedding N f) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*rationalEtaCube pos three^i.val*rationalJ N^k.val*h^3 := by
  obtain ⟨m,hm⟩ := three
  subst N
  have cop : ¬3 ∣ m := by
    rintro ⟨t,rfl⟩
    exact depth ⟨t,by omega⟩
  apply factor_of_parabolic_values pos (dvd_mul_right 3 m) nx etaGenerator_ne_zero gammaGenerator_ne_zero
    fx (embedding_etaCube pos _).symm (gammaCube_rational _)
    (etaGenerator_slash (translation 3)) (gammaGenerator_slash T)
    (eta_lower_multiple m) (gamma_lower_multiple m)
  exact parabolic_basis_single cop

/-- At levels prime to three the exponent of the eta-quotient is zero. -/
def etaFactor (N : ℕ) (pos : 0 < N) : jField N := if lev : 3 ∣ N then rationalEtaCube pos lev else 1

/-- Manuscript Lemma K, with its condition on i when 3 does not divide the level. -/
theorem kernel_away_from_nine {N : ℕ} (pos : 0 < N) (depth : ¬9 ∣ N) (f : jField N) (nf : f ≠ 0)
    (root : ∃ x : tower, x^3 = fieldEmbedding N f) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), (¬3 ∣ N → i = 0) ∧ c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*etaFactor N pos^i.val*rationalJ N^k.val*h^3 := by
  obtain ⟨x,fx⟩ := root
  have nx : x ≠ 0 := fun z ↦ (map_ne_zero (fieldEmbedding N)).mpr nf (fx.symm.trans (by simp [z]))
  by_cases lev : 3 ∣ N
  · obtain ⟨i,k,c,h,nc,nh,e⟩ := ramified_cubic_kernel pos lev depth nx f fx
    exact ⟨i,k,c,h,fun neg ↦ (neg lev).elim,nc,nh,by simpa [etaFactor,lev] using e⟩
  · obtain ⟨k,c,h,nc,nh,e⟩ := unramified_cubic_kernel pos lev nx f fx
    exact ⟨0,k,c,h,fun _ ↦ rfl,nc,nh,by simpa using e⟩

end OggCES.J0.CubicCharacter
