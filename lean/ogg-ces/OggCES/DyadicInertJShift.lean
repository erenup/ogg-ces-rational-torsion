import OggCES.DyadicCorrectionEtaUnit
import OggCES.DyadicEisensteinEtaExpansion
import OggCES.DyadicJShiftInterior
import OggCES.MeromorphicGammaZeroField

/-! # Removing the j−1728 factor at levels admitting an inert divisor -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup CongruenceFourier UpperHalfPlane ModularForm EisensteinSeries Function Filter
  IntegralFourier FourierDivisor CubicCharacter LargePrime TernaryUnits
open scoped MatrixGroups Manifold Topology

private theorem cusp_apply {q : ℂ} (hq : q ≠ 0) (N : ℕ) (F : ℍ→ℂ) (g : SL(2,ℤ)) :
    cuspGerm N F g q = F (g • ofComplex (Periodic.invQParam (gammaZeroCuspWidth N g) q)) :=
  Periodic.cuspFunction_eq_of_nonzero _ _ hq

/-- A square identity involving j and a meromorphic modular unit implies
meromorphicity of the invariant analytic root at the actual cusp widths. -/
private theorem corrected_cusps {N : ℕ} (np : 0 < N) (F V : ℍ→ℂ) (hol : MDiff F)
    (inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ, F (g • z) = F z)
    (vmer : ∀ g, MeromorphicAt (cuspGerm N V g) 0)
    (sq : ∀ z, F z^2 = (analyticJ z-1728)*V z)
    (g : SL(2,ℤ)) : MeromorphicAt (cuspGerm N F g) 0 := by
  apply cusp_of_power np (by decide : 0 < 2) hol inv g
  have jw : MeromorphicAt (cuspGerm N analyticJ g) 0 := by
    let w := gammaZeroCuspWidth N g
    change MeromorphicAt (cuspFunction w (fun z : ℍ ↦ analyticJ (g • z))) 0
    rw [show (fun z : ℍ ↦ analyticJ (g • z)) = analyticJ from funext (analyticJ_invariant g)]
    exact cusp_J_meromorphic w (Nat.div_pos (Nat.le_of_dvd np (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ np))
  have germ : cuspGerm N (F^2) g =ᶠ[𝓝[≠] 0] (cuspGerm N analyticJ g - fun _ ↦ 1728) * cuspGerm N V g := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have nz : q ≠ 0 := hq
    simp only [Pi.mul_apply,Pi.sub_apply,cusp_apply nz,Pi.pow_apply,sq]
  exact (MeromorphicAt.meromorphicAt_congr germ).mpr ((jw.sub (MeromorphicAt.const _ _)).mul (vmer g))

private theorem square_in_field {N : ℕ} {h u : Functions N} {H V : ℍ→ℂ}
    (rh : RationalUnit.RepresentsUnit h H) (ru : RationalUnit.RepresentsUnit u V)
    (sq : ∀ z, H z^2 = (analyticJ z-1728)*V z) :
    2 • h = jMinus1728 N + u := by
  obtain ⟨i,fi,vi⟩ := rh
  obtain ⟨a,fa,va⟩ := ru
  let j := dilatedJGenerator 1 one_pos
  let s : Fin 3 → TowerGenerator := ![i,j,a]
  let P : MvPolynomial (Fin 3) ℤ := (.X 0)^2 - (.X 1-1728)*(.X 2)
  have zero (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (s k).f z) P=0 := by
    have dz : dilatePoint 1 one_pos z = z := by ext; simp [dilatePoint]
    simpa [s,P,j,dilatedJGenerator,fi,fa,dz] using sub_eq_zero.mpr (sq z)
  have rel := (TowerGenerator.relation_order_iff s P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun w ↦ zero (ofComplex w))
  have eqn : i.value^2 = (jValue-1728)*a.value := by simpa [s,P,j,jValue,sub_eq_zero] using rel
  apply Additive.toMul.injective
  apply Units.ext
  change h.toMul.val^2 = (rationalJ N - 1728) * u.toMul.val
  apply (fieldEmbedding N).injective
  rw [map_pow,map_mul,map_sub,map_ofNat,embedding_j]
  change (rationalFixedEmbedding N h.toMul.val).val^2 = (jValue-1728)*(rationalFixedEmbedding N u.toMul.val).val
  rwa [← vi,← va]

/-- At level t ≡ 3 mod 4, φ = (E₆/η¹²)(η(z)/η(tz))⁶ is a rational
function and U = (η(z)/η(tz))¹² is a rational modular unit. They satisfy
φ² = (j−1728)U on X₀(t), and U has zero mod-two pattern. -/
theorem rational_inert_correction {t : ℕ} (tp : 0 < t) (rt : (t:ZMod 4) = -1) :
    ∃ u h : Functions t, RationalUnit.RepresentsUnit u (correctionEtaUnit t) ∧
      RationalUnit.RepresentsUnit h (fun z : ℍ ↦ gammaThree z * (eta z/eta ((t:ℂ)*z))^6) ∧
      openDivisor tp.ne' u = 0 ∧ PadicDisc.rationalFourierPattern 2 t u = 0 ∧
      2 • h = jMinus1728 t + u := by
  obtain ⟨cuspU,u,ru,du,pu⟩ := rational_correction_eta_unit tp rt
  let r := correctionWeights t
  let H := (E₆ : ℍ→ℂ)*etaProduct t r
  have value : H = (fun z : ℍ ↦ gammaThree z * (eta z/eta ((t:ℂ)*z))^6) := funext (e6_correction_identity tp)
  have square (z : ℍ) : H z ^ 2 = (analyticJ z-1728)*correctionEtaUnit t z := by
    rw [value]
    change (gammaThree z * (eta z/eta ((t:ℂ)*z))^6)^2 = _
    rw [mul_pow,gammaThree_square,← pow_mul]
    rfl
  have inv : ∀ g ∈ Gamma0 t, ∀ z : ℍ, H (g • z) = H z := by
    rw [value]
    exact fun _ hg z ↦ corrected_gammaThree_invariant tp rt hg z
  obtain ⟨k,hk⟩ := shape_of_three_mod_four rt
  have ord : ∑ d ∈ t.divisors, (d:ℤ)*r d = 24*(-((k:ℤ)+1)) := by
    rw [correction_leading_sum tp,hk]
    push_cast
    ring
  have hol : MDiff H := (ModularFormClass.holo E₆).mul (etaProduct_holomorphic t r)
  obtain ⟨h,rh⟩ := rational_e6_eta_product tp r _ ord inv (corrected_cusps tp H _ hol inv cuspU square)
  exact ⟨u,h,ru,value ▸ rh,du,pu,square_in_field rh ru square⟩

/-- Every positive level with a divisor t ≡ 3 modulo four admits the
factorization of j−1728 as a rational modular unit times a rational square. -/
theorem jMinus1728_split_of_inert_divisor {N t : ℕ} (np : 0 < N) (dt : t ∣ N) (rt : (t:ZMod 4) = -1) :
    Splits (openDivisor np.ne') 2 (jMinus1728 N) := by
  have tp := Nat.pos_of_dvd_of_pos dt np
  obtain ⟨u,h,_,_,du,_,eqn⟩ := rational_inert_correction tp rt
  apply pull_jMinus1728_split np dt tp
  exact ⟨-u,h,by rw [map_neg,du,neg_zero],by rw [eqn]; abel⟩

end OggCES.J0.DyadicCharacter
