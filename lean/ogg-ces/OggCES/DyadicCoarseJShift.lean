import OggCES.DyadicEllipticLevelCriterion
import OggCES.DyadicEllipticMultiplier
import OggCES.DyadicEllipticOrbit
import OggCES.FourierAffinePicard
import OggCES.OpenPlaceSeparation

/-! # The coarse divisor of j−1728 at the order-two elliptic locus -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  CongruenceSubgroup CubicCharacter IntegralFourier FourierDivisor LargePrime
open scoped Polynomial MatrixGroups
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- The complex elliptic point defines a closed point of the rational
normalization. Its order on the upper half-plane is twice the normalized
order of the rational closed point, where j−1728 has a simple zero. -/
theorem coarse_elliptic_place {N : ℕ} (np : 0 < N) (z : ℍ) (g : Gamma0 N) (fixed : g.val • z = z)
    (der : deriv (meromorphicRootMobius g.val) (z:ℂ) = -1) (ell : analyticJ z = 1728) :
    ∃ v : HeightOneSpectrum (affineRing ℚ N np.ne'), openDivisor np.ne' (jMinus1728 N) v = 1 ∧
      ∀ x : field ℚ N np.ne', -log (interiorValuation np z x) = 2 * -log (v.valuation _ x) := by
  let A := affineRing ℚ N np.ne'
  let K := field ℚ N np.ne'
  let t : A := algebraMap ℚ[X] A (X-C (1728:ℚ))
  let y := (jMinus1728 N).toMul.val
  have coord : functionHom np.ne' (rationalJ N) = polynomialBase ℚ N np.ne' X := by
    apply Subtype.ext
    exact (polynomialBase_X ℚ N np.ne').symm
  have ct : polynomialBase ℚ N np.ne' (C (1728:ℚ)) = (1728:K) := by rw [polynomialBase_C,map_ofNat]
  have et : algebraMap A K t = functionHom np.ne' y := by
    change polynomialBase ℚ N np.ne' (X-C (1728:ℚ)) = functionHom np.ne' (rationalJ N-1728)
    rw [map_sub,map_sub,ct,coord,map_ofNat]
  have nt : t ≠ 0 := by
    intro zero
    have eqn : functionHom np.ne' y = 0 := by rw [← et,zero,map_zero]
    exact (jMinus1728 N).toMul.ne_zero ((map_eq_zero _).mp eqn)
  have two : -log (interiorValuation np z (functionHom np.ne' y)) = 2 := by
    have ord := interior_order_jMinus1728 np z
    change -log (towerValuation z (rationalFixedEmbedding N y).val) = _ at ord
    simpa only [ell,if_true,towerValuation_rational np] using ord
  have vn : interiorValuation np z (functionHom np.ne' y) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr (jMinus1728 N).toMul.ne_zero)
  have small : interiorValuation np z (algebraMap A K t) < 1 := by
    rw [et,← exp_log vn,← exp_zero]
    exact exp_lt_exp.mpr (by omega)
  obtain ⟨v,ev,_⟩ := OpenPlaceSeparation.exists_center_of_small _ (interior_bounded np z) nt small
  obtain ⟨m,pos,scale⟩ := OpenPlaceSeparation.order_multiplier v ev
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨u,hu⟩ := AffinePicard.functionHom_surjective np.ne' π
  have un : u ≠ 0 := by
    intro zero
    have p0 : π = 0 := by rw [← hu,zero,map_zero]
    rw [p0,map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have even := even_order_at_fixed_point g z fixed der u un
  change (2:ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N u).val) at even
  rw [towerValuation_rational np,hu,scale,hπ,log_exp] at even
  have em : (2:ℤ) ∣ m := by simpa using even
  let o := -log (v.valuation K (functionHom np.ne' y))
  have eqn : 2 = m*o := two.symm.trans (scale _)
  have om : m ∣ (2:ℤ) := ⟨o,eqn⟩
  have em2 : m = 2 := le_antisymm (Int.le_of_dvd (by decide) om) (Int.le_of_dvd pos em)
  refine ⟨v,?_,em2 ▸ scale⟩
  change o = 1
  rw [em2] at eqn
  omega

/-- On every positive level the elliptic factor splits as a rational
unit times a square exactly when −1 has no square root modulo N. -/
theorem jMinus1728_split_iff {N : ℕ} (np : 0 < N) :
    Splits (openDivisor np.ne') 2 (jMinus1728 N) ↔ ¬ ∃ x : ZMod N, x^2 = -1 := by
  refine ⟨?_,jMinus1728_split_of_no_root np⟩
  rintro ⟨u,h,du,e⟩ ⟨x,hx⟩
  obtain ⟨z,g,fix,_,ell,der⟩ := elliptic_point_of_root np hx
  obtain ⟨v,one,_⟩ := coarse_elliptic_place np z g fix der ell
  rw [e,map_add,du,zero_add,map_nsmul,Finsupp.smul_apply,nsmul_eq_mul] at one
  omega

/-- An even open divisor eliminates the exceptional exponent of j−1728
from a rational factorization, whether or not the level has elliptic points. -/
theorem remove_elliptic_factor {N : ℕ} (np : 0 < N) {f u h : Functions N} {k : ℤ}
    (div : Allowed (openDivisor np.ne') 2 f) (unit : openDivisor np.ne' u = 0)
    (fac : f = u + k • jMinus1728 N + 2 • h) : Splits (openDivisor np.ne') 2 f := by
  by_cases root : ∃ x : ZMod N, x^2 = -1
  · obtain ⟨x,hx⟩ := root
    obtain ⟨z,g,fix,_,ell,der⟩ := elliptic_point_of_root np hx
    obtain ⟨v,one,_⟩ := coarse_elliptic_place np z g fix der ell
    obtain ⟨D,dD⟩ := div
    have atv := DFunLike.congr_fun dD v
    rw [fac,map_add,map_add,unit,zero_add,map_zsmul,map_nsmul,Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.smul_apply,one,zsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at atv
    have val : k + 2 * (openDivisor np.ne' h v) = 2 * D v := by simpa using atv
    obtain ⟨b,hb⟩ : (2:ℤ) ∣ k := by use D v - openDivisor np.ne' h v; omega
    refine ⟨u,b • jMinus1728 N + h,unit,?_⟩
    rw [fac,hb,mul_smul,two_zsmul,two_nsmul,two_nsmul]
    abel
  · obtain ⟨v,a,dv,ea⟩ := jMinus1728_split_of_no_root np root
    refine ⟨u+k • v,k • a+h,by rw [map_add,unit,map_zsmul,dv,zsmul_zero,add_zero],?_⟩
    rw [fac,ea,zsmul_add,two_nsmul,two_nsmul,zsmul_add]
    abel

end OggCES.J0.DyadicCharacter

