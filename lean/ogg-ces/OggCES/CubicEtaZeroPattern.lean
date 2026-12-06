import OggCES.TernaryEtaPairUnits
import OggCES.CubicEtaModularUnits

/-! # The Euler pattern of the cubic eta unit -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open CubicCharacter CongruenceFourier IntegralFourier FourierDivisor ModularForm UpperHalfPlane
open scoped MatrixGroups

private theorem generator_power_value (i j : TowerGenerator) (n : ℕ) (eqn : ∀ z : ℍ, i.f z ^ n = j.f z) :
    i.value^n = j.value := by
  let s : Fin 2 → TowerGenerator := ![i,j]
  let P : MvPolynomial (Fin 2) ℤ := (.X 0)^n - .X 1
  have at_point (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (s k).f z) P = 0 := by
    simpa [s,P] using sub_eq_zero.mpr (eqn z)
  have rel := (TowerGenerator.relation_order_iff s P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun w ↦ at_point (ofComplex w))
  simpa [s,P,sub_eq_zero] using rel

/-- At any level divisible by three the square of the cubic eta unit is the
weight-zero eta quotient with exponents 24 and -24. Its Euler exponents
vanish modulo three, so the same holds for the unsquared unit. -/
theorem etaCube_pattern {N : ℕ} (pos : 0<N) (lev : 3 ∣ N) (v : Functions N)
    (val : v.toMul.val = rationalEtaCube pos lev) : PadicDisc.rationalFourierPattern 3 N v = 0 := by
  let A (k : ℕ) := 3*pair 1 3 k
  have first : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N,pos.ne'⟩
  have third : 3 ∈ N.divisors := Nat.mem_divisors.mpr ⟨lev,pos.ne'⟩
  have coeff : (fun k ↦ 8*A k) = (fun k ↦ 24*pair 1 3 k) := by funext k; dsimp [A]; ring
  have sum : (∑ k ∈ N.divisors, A k) = 0 := by simp [A,← Finset.mul_sum,pair_sum first third]
  have ord : (∑ k ∈ N.divisors, (k:ℤ)*(8*A k)) = 24*(-2) := by
    change (∑ k ∈ N.divisors, (k:ℤ)*(fun t ↦ 8*A t) k) = _
    rw [coeff,weighted_pair first third (fun k ↦ (k:ℤ)) 24]
    norm_num
  have vals (z : ℍ) : etaProduct N (fun k ↦ 8*A k) z = etaQuotient z^6 := by
    rw [coeff,pair_product first third 24]
    simp [etaQuotient,← pow_mul]
  obtain ⟨u,rep,_,pat⟩ := rational_eta_eight pos A sum (-2) ord (by
    intro g hg z
    have hg3 := GoodHecke.lower_iff.mpr ((Int.natCast_dvd_natCast.mpr lev).trans (GoodHecke.lower_iff.mp hg))
    rw [vals,vals,show (6:ℕ) = 3*2 by decide,pow_mul,pow_mul,etaQuotient_cube_invariant ⟨g,hg3⟩ z])
  obtain ⟨i,fi,iv⟩ := rep
  have sixth : etaGenerator.value^6 = i.value := generator_power_value etaGenerator i 6 fun z ↦ by
    rw [fi]; exact (vals z).symm
  have eqn : 2 • v = u := by
    apply Additive.toMul.injective
    apply Units.ext
    apply (fieldEmbedding N).injective
    change fieldEmbedding N (v.toMul.val^2) = fieldEmbedding N u.toMul.val
    rw [map_pow,val,embedding_etaCube,← pow_mul]
    exact sixth.trans iv
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    have pu := pat _ (Nat.succ_pos n)
    rw [coeff,pair_euler first third] at pu
    have zero : PadicDisc.rationalFourierPattern 3 N u (n+1) = 0 := by
      simpa only [Int.cast_mul,Int.cast_ofNat,show (24:ZMod 3)=0 from by decide,zero_mul] using pu
    rw [← eqn,map_nsmul,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat] at zero
    exact (mul_eq_zero.mp zero).resolve_left (by decide : (2:ZMod 3) ≠ 0)

end OggCES.J0.TernaryUnits
