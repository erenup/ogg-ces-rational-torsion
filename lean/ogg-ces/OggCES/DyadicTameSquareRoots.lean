import OggCES.QuadraticTowerFactorization

/-! # Lifting the tame quadratic correction along a forgetful map -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter PadicDisc LargePrime

private theorem forgetful_fourier_value {K : Type*} [Field K] {S T : Subfield K} (d : S ≤ T) (f : Additive Sˣ) :
    (Units.map T.subtype.toMonoidHom).toAdditive ((Units.map (Subfield.inclusion d).toMonoidHom).toAdditive f)=
      (Units.map S.subtype.toMonoidHom).toAdditive f := rfl

/-- A tame correction at level M serves at all odd multiples N whose unit
group is cyclic. The correcting rational modular unit is independent of the
function f. Its normalized binary Fourier pattern is zero. -/
theorem factorization_above_tame_unit {M N : ℕ} (mp : 0<M) (np : 0<N) (d : M∣N) (odd : Odd N)
    [IsCyclic (ZMod N)ˣ] (u : Functions M) {y : tower} (e : ℕ) (χ : (ZMod M)ˣ →* towerˣ)
    (du : openDivisor mp.ne' u=0) (zero : rationalFourierPattern 2 M u=0)
    (py : y^2=fieldEmbedding M u.toMul.val) (nt : χ≠1) (sq : ∀ d, χ d^2=1)
    (law : ∀ g : Gamma0 M, modularSlash g.val y=
      (signCharacter tower g.val:tower)^e*(χ (diagonalUnit M g):tower)*y) :
    let U := Forgetful.pullFunctions d u
    openDivisor np.ne' U=0 ∧ rationalFourierPattern 2 N U=0 ∧
      ∀ (f : Functions N) (x : tower), x^2=fieldEmbedding N f.toMul.val →
        ∃ (δ k : ℕ) (c : ℚˣ) (h : Functions N), δ≤1 ∧ k≤1 ∧
        f=Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+δ • U+k • jMinus1728 N+2 • h := by
  let : NeZero N := ⟨np.ne'⟩
  let U := Forgetful.pullFunctions d u
  have py' : y^2=fieldEmbedding N U.toMul.val := py.trans (fieldEmbedding_pullFunctions d u).symm
  let θ := χ.comp (ZMod.unitsMap d)
  have ntθ : θ≠1 := by
    intro eqn
    apply nt
    apply MonoidHom.ext
    intro z
    obtain ⟨t,rfl⟩ := ZMod.unitsMap_surjective d z
    exact DFunLike.congr_fun eqn t
  have θsq (t) : θ t^2=1 := sq _
  have lawY (g : Gamma0 N) : modularSlash g.val y=
      (signCharacter tower g.val:tower)^e*(θ (diagonalUnit N g):tower)*y := by
    have hg : (lowerGammaZero d g).val=g.val := rfl
    simpa only [hg,diagonalUnit_lower,θ,MonoidHom.comp_apply] using law (lowerGammaZero d g)
  refine ⟨by rw [Forgetful.pull_principal mp.ne' np.ne',du,map_zero],?_,
    fun f _ power ↦ tower_factorization_of_tame_generator np odd U e θ py' ntθ θsq lawY f power⟩
  have val : fourier N U = fourier M u := forgetful_fourier_value (jField_mono d) u
  exact (congrArg ((Weierstrass.pattern 2).comp (padic 2)) val).trans zero

/-- In a factorization with an elliptic factor the open-divisor parity
already suffices to recover a unit times a rational square. -/
theorem split_of_tame_factorization {N : ℕ} (np : 0<N) {f U : Functions N}
    (inside : Allowed (openDivisor np.ne') 2 f) (unit : openDivisor np.ne' U=0)
    {k δ : ℕ} {c : ℚˣ} {h : Functions N}
    (fac : f=Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+δ • U+k • jMinus1728 N+2 • h) :
    Splits (openDivisor np.ne') 2 f := by
  apply remove_elliptic_factor (k:=(k:ℤ)) np inside _ (by simpa only [natCast_zsmul] using fac)
  rw [map_add,rational_constant_open_divisor np,map_nsmul,unit,nsmul_zero,zero_add]

end OggCES.J0.DyadicCharacter

