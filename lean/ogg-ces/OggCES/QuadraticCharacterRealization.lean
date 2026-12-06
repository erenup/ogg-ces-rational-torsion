import OggCES.QuadraticPrimeWitness
import OggCES.DyadicTameSquareRoots

/-! # Rational modular units realizing products of tame quadratic characters -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter PadicDisc

/-- A rational modular unit whose tower square root realizes the given
Dirichlet character, up to a power of the level-two sign character. -/
def HasQuadraticUnit {N : ℕ} (np : 0<N) (χ : (ZMod N)ˣ →* towerˣ) : Prop :=
  ∃ (u : Functions N) (y : tower) (e : ℕ), openDivisor np.ne' u=0 ∧ rationalFourierPattern 2 N u=0 ∧
    y^2=fieldEmbedding N u.toMul.val ∧ ∀ g : Gamma0 N,
    modularSlash g.val y=(signCharacter tower g.val:tower)^e*(χ (diagonalUnit N g):tower)*y

theorem quadraticUnit_one {N : ℕ} (np : 0<N) : HasQuadraticUnit np 1 := by
  exact ⟨0,1,0,map_zero _,map_zero _,by change (1:tower)^2=fieldEmbedding N 1; simp,by simp⟩

theorem quadraticUnit_mul {N : ℕ} {np : 0<N} {χ ψ : (ZMod N)ˣ →* towerˣ}
    (first : HasQuadraticUnit np χ) (second : HasQuadraticUnit np ψ) : HasQuadraticUnit np (χ*ψ) := by
  obtain ⟨u,x,i,du,zu,px,lx⟩ := first
  obtain ⟨v,y,k,dv,zv,py,ly⟩ := second
  refine ⟨u+v,x*y,i+k,by rw [map_add,du,dv,add_zero],by rw [map_add,zu,zv,add_zero],?_,?_⟩
  · change (x*y)^2=fieldEmbedding N (u.toMul.val*v.toMul.val)
    rw [mul_pow,px,py,map_mul]
  · intro g
    rw [map_mul,lx,ly,pow_add,MonoidHom.mul_apply,Units.val_mul]
    ring

private theorem included_fourier {F : Type*} [Field F] {S T : Subfield F} (d : S ≤ T) (u : Additive Sˣ) :
    (Units.map T.subtype.toMonoidHom).toAdditive ((Units.map (Subfield.inclusion d).toMonoidHom).toAdditive u)=
      (Units.map S.subtype.toMonoidHom).toAdditive u := rfl

/-- A realizing unit pulls back along the forgetful morphism. The
Dirichlet character is inflated by the ordinary map on residue units. -/
theorem quadraticUnit_pull {M N : ℕ} (mp : 0<M) (np : 0<N) (d : M∣N) {χ : (ZMod M)ˣ →* towerˣ}
    (realized : HasQuadraticUnit mp χ) : HasQuadraticUnit np (χ.comp (ZMod.unitsMap d)) := by
  obtain ⟨u,y,e,du,zu,py,ly⟩ := realized
  let U := Forgetful.pullFunctions d u
  have four : fourier N U = fourier M u := included_fourier (jField_mono d) u
  refine ⟨U,y,e,?_,(congrArg ((Weierstrass.pattern 2).comp (padic 2)) four).trans zu,
    py.trans (fieldEmbedding_pullFunctions d u).symm,?_⟩
  · exact (Forgetful.pull_principal mp.ne' np.ne' d u).trans (by rw [du,map_zero])
  · intro g
    have hg : (lowerGammaZero d g).val=g.val := rfl
    simpa only [hg,diagonalUnit_lower,MonoidHom.comp_apply] using ly (lowerGammaZero d g)

/-- Every quadratic Dirichlet character modulo a positive power of a
prime congruent to one modulo four has a realizing rational unit. -/
theorem quadraticUnit_split_prime_power {p : ℕ} (prime : p.Prime) (res : p%4=1) (a : ℕ)
    (χ : (ZMod (p^(a+1)))ˣ →* towerˣ) (sq : ∀ t, χ t^2=1) : HasQuadraticUnit (pow_pos prime.pos _) χ := by
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero (p^(a+1)) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let := ZMod.isCyclic_units_of_prime_pow p prime (by omega) (a+1)
  let d := dvd_pow_self p (Nat.succ_ne_zero a)
  obtain ⟨u,y,e,ψ,_,du,zu,py,nt,qs,ly⟩ := split_prime_quadratic_witness prime res
  let θ := ψ.comp (ZMod.unitsMap d)
  have nontrivial : θ≠1 := by
    intro eqn
    apply nt
    apply MonoidHom.ext
    intro t
    obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective d t
    exact DFunLike.congr_fun eqn v
  rcases quadratic_eq_one_or_generator χ θ nontrivial sq (fun t ↦ qs _) with tr | eqn
  · exact tr ▸ quadraticUnit_one _
  · rw [eqn]
    exact quadraticUnit_pull prime.pos (pow_pos prime.pos _) d ⟨u,y,e,du,zu,py,ly⟩

end OggCES.J0.DyadicCharacter

