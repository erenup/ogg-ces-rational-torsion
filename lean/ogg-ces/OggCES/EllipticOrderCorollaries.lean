import OggCES.CubicSplitPrimeLevels
import OggCES.QuadraticDirichletRestriction
import OggCES.EvenLevelTwoFactorization
import OggCES.OddLevelEllipticAndCuspidal

/-! # Orders at the elliptic points of the coarse modular curve -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits CongruenceFourier CubicCharacter DyadicCharacter
local notation "pat" => rationalFourierPattern 3

private theorem interior_zero_cube {N : ℕ} (np : 0<N) (f : Functions N)
    (inside : InteriorMultiple 3 f) (zero : pat N f=0) : ∃ x : tower, x^3=fieldEmbedding N f.toMul.val := by
  let hp := Nat.mul_pos (by decide : 0<9) np
  let d := dvd_mul_left N 9
  let F := Forgetful.pullFunctions d f
  have atnine : InteriorMultiple 3 F := fun z => by simpa only [F,fieldEmbedding_pullFunctions] using inside z
  have allowed := (open_iff_interior_nine hp (dvd_mul_right 9 N) F).mpr atnine
  have pattern : pat (9*N) F=0 := (pattern_forget d 3 f).trans zero
  obtain ⟨x,h⟩ := (tower_cube_iff_zero hp F allowed).mpr pattern
  exact ⟨x,by simpa only [F,fieldEmbedding_pullFunctions] using h⟩

/-- For a level supported on primes 1 modulo three, every rational function
with triple analytic orders is a rational modular unit times a power of j
times a rational cube. This proves the function statement of Corollary ellF. -/
theorem interior_decomposition_at_split_cubic_level {N : ℕ} (np : 0<N) (good : GoodFactors N)
    (f : Functions N) (inside : InteriorMultiple 3 f) :
    ∃ (u h : Functions N) (b : ZMod 3), openDivisor np.ne' u=0 ∧ f=u+b.val • jUnit N+3 • h := by
  let nine : 0<9 := by decide
  let hp := Nat.mul_pos nine np
  let δ := (Units.map (degeneracy nine.ne' (dvd_refl (9*N))).toMonoidHom).toAdditive
  let F := δ f
  have iF : InteriorMultiple 3 F := by
    intro z
    change (3:ℤ)∣ -WithZero.log (towerValuation z (rationalFixedEmbedding (9*N) (degeneracy nine.ne' (dvd_refl _) f.toMul.val)).val)
    rw [← multiply_degeneracy nine,← divide_dilatePoint nine z,← towerValuation_divide nine,towerDivide_multiply]
    exact inside _
  have aF := (open_iff_interior_nine hp (dvd_mul_right 9 N) F).mpr iF
  obtain ⟨D,dD⟩ := aF
  have sf := cubic_factorization_split_factors 2 np good hp (by norm_num) F D dD
  obtain ⟨w,hw,ew⟩ := (splits_iff_realized hp F ⟨D,dD⟩).mp sf
  change openDivisor hp.ne' w=0 at hw
  change pat (9*N) w=pat (9*N) F at ew
  let e := pat N f
  have scale (n : ℕ) : pat (9*N) w (9*n)=e n := by
    rw [ew,pattern_of_dilation 3 nine.ne' (dvd_refl (9*N)) f F rfl,patternB,if_pos (dvd_mul_right 9 n),Nat.mul_div_cancel_left _ nine]
  have sh (n : ℕ) (hn : 0<n) : e n=e (n.gcd N) := by
    have h := (RationalUnit.analyticUnits 3 hp).shape hp w hw (9*n) (Nat.mul_pos nine hn)
    change pat (9*N) w (9*n)=pat (9*N) w ((9*n).gcd (9*N)) at h
    rwa [Nat.gcd_mul_left,scale,scale] at h
  have top : e N=0 := by
    rw [← scale N]
    exact (RationalUnit.analyticUnits 3 hp).vanishes hp w hw _ hp (dvd_refl _)
  obtain ⟨u,hu,ev⟩ := e3_good np good e top
  let g := f-u
  have ig : InteriorMultiple 3 g := by
    have ui := interior_of_open np u (show Allowed (openDivisor np.ne') 3 u from ⟨0,by rw [hu,nsmul_zero]⟩)
    simpa only [g,one_nsmul] using interior_sub_nsmul inside ui 1
  have zg : pat N g=0 := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change pat N (f-u) (n+1)=0
      rw [map_sub,Pi.sub_apply,ev,← sh _ (Nat.succ_pos n),sub_self]
  have free := Nat.prime_three.coprime_iff_not_dvd.mp (good_coprime_three good)
  obtain ⟨i,k,c,h,iz,nc,nh,fac⟩ := kernel_away_from_nine np (fun d => free ((by decide : 3∣9).trans d))
    g.toMul.val g.toMul.ne_zero (interior_zero_cube np g ig zg)
  let C := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom (Units.mk0 c nc))
  let H := Additive.ofMul (Units.mk0 h nh)
  have eqn : f-u=C+k.val • jUnit N+3 • H := by
    apply Additive.toMul.injective
    apply Units.ext
    change g.toMul.val=(c:jField N)*rationalJ N^k.val*h^3
    simpa only [iz free,ZMod.val_zero,pow_zero,mul_one] using fac
  have zc : openDivisor np.ne' C=0 := rational_constant_open_divisor np (Units.mk0 c nc)
  refine ⟨u+C,H,k,by rw [map_add,hu,zc,zero_add],?_⟩
  rw [sub_eq_iff_eq_add.mp eqn]
  abel

/-- At any two elliptic places of order three, the orders of the same
rational function are congruent modulo three (manuscript Corollary ellF). -/
theorem elliptic_orders_mod_three {N : ℕ} (np : 0<N) (good : GoodFactors N) (f : Functions N)
    (inside : InteriorMultiple 3 f) {v w : IsDedekindDomain.HeightOneSpectrum (GlobalTate.affineRing ℚ N np.ne')}
    (hv : openDivisor np.ne' (jUnit N) v=1) (hw : openDivisor np.ne' (jUnit N) w=1) :
    (3:ℤ)∣openDivisor np.ne' f v-openDivisor np.ne' f w := by
  obtain ⟨u,h,b,hu,fac⟩ := interior_decomposition_at_split_cubic_level np good f inside
  refine ⟨openDivisor np.ne' h v-openDivisor np.ne' h w,?_⟩
  simp only [fac,map_add,map_nsmul,hu,zero_add,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hv,hw,mul_one]
  ring

end OggCES.J0.CubicDescent

namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor CubicDescent

/-- The orders at the elliptic places of order two on X₀(2M) have the
same parity for odd M (manuscript Corollary ell2M). -/
theorem even_level_elliptic_parity {M : ℕ} (mp : 0<M) (odd : Odd M) (f : Functions (2*M))
    (inside : InteriorMultiple 2 f)
    {v w : IsDedekindDomain.HeightOneSpectrum (GlobalTate.affineRing ℚ (2*M) (Nat.mul_pos (by decide) mp).ne')}
    (hv : openDivisor (Nat.mul_pos (by decide : 0<2) mp).ne' (jMinus1728 (2*M)) v=1)
    (hw : openDivisor (Nat.mul_pos (by decide : 0<2) mp).ne' (jMinus1728 (2*M)) w=1) :
    Even (openDivisor (Nat.mul_pos (by decide : 0<2) mp).ne' f v-openDivisor (Nat.mul_pos (by decide : 0<2) mp).ne' f w) := by
  obtain ⟨u,h,b,_,hu,fac⟩ := level_two_odd_interior_decomposition mp odd f inside
  refine ⟨openDivisor (Nat.mul_pos (by decide : 0<2) mp).ne' h v-openDivisor (Nat.mul_pos (by decide : 0<2) mp).ne' h w,?_⟩
  simp only [fac,map_add,natCast_zsmul,map_nsmul,hu,zero_add,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hv,hw,mul_one]
  ring

end OggCES.J0.DyadicCharacter

