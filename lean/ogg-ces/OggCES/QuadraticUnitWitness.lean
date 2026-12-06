import OggCES.SharpEtaFourier
import OggCES.QuadraticDirichletRestriction

/-! # Detecting the tame quadratic multiplier of the sharp eta unit -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter
  PadicDisc LargePrime

/-- A fixed square root descends to the rational field up to a rational scalar. -/
theorem rational_factor_of_fixed_square {N : ℕ} (np : 0<N) (f : Functions N) {x : tower}
    (nx : x≠0) (power : x^2=fieldEmbedding N f.toMul.val) (fixed : x∈slashFixed (Gamma0 N)) :
    ∃ (c : ℚˣ) (h : Functions N),
      f = Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+2 • h := by
  obtain ⟨b,c,nc,e⟩ := rational_radical_up_to_scalar np (by decide : 0<2) x nx fixed _ power.symm
  have eqn : f.toMul.val = (c:jField N)*b^2 := Subtype.ext e
  have nb : b≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),mul_zero] at eqn
    exact f.toMul.ne_zero eqn
  refine ⟨Units.mk0 c nc,Additive.ofMul (Units.mk0 b nb),?_⟩
  apply Additive.toMul.injective
  exact Units.ext eqn

/-- A nonsquare rational modular unit of zero binary Euler pattern at a split
odd prime gives a nontrivial quadratic Dirichlet multiplier. Triviality
would force either a rational square up to scalar or a splitting of j−1728
at an elliptic place. -/
theorem split_prime_quadratic_witness_of_unit {p : ℕ} (prime : p.Prime) (res : p%4=1) (u : Functions p)
    (unit : openDivisor prime.ne_zero u=0) (zero : rationalFourierPattern 2 p u=0)
    (prim : ∀ (c : ℚˣ) (h : Functions p), u ≠ Additive.ofMul (Units.map
      (algebraMap ℚ (jField p)).toMonoidHom c)+2 • h) :
    ∃ (y : tower) (e : ℕ) (χ : (ZMod p)ˣ →* towerˣ),
      openDivisor prime.ne_zero u=0 ∧ rationalFourierPattern 2 p u=0 ∧ y^2=fieldEmbedding p u.toMul.val ∧ χ≠1 ∧
      (∀ d, χ d^2=1) ∧ ∀ g : Gamma0 p, modularSlash g.val y =
        (signCharacter tower g.val:tower)^e*(χ (diagonalUnit p g):tower)*y := by
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero p := ⟨prime.ne_zero⟩
  have div : Allowed (openDivisor prime.ne_zero) 2 u := ⟨0,by rw [unit,nsmul_zero]⟩
  obtain ⟨y,power⟩ := tower_square_of_zero_pattern prime.pos u div zero
  have ny : y≠0 := fun z ↦ (map_ne_zero _).mpr u.toMul.ne_zero (power.symm.trans (by rw [z]; norm_num))
  obtain ⟨e,χ,small,_,sq,law⟩ := tower_multiplier_odd_level prime.pos
    (prime.odd_of_ne_two (by omega)) ny _ power
  refine ⟨y,e,χ,unit,zero,power,?_,sq,law⟩
  intro trivial
  have signlaw (g : Gamma0 p) : modularSlash g.val y=(signCharacter tower g.val:tower)^e*y := by
    simpa only [trivial,MonoidHom.one_apply,Units.val_one,mul_one] using law g
  rcases (by omega : e=0 ∨ e=1) with rfl | rfl
  · have fixed : y∈slashFixed (Gamma0 p) := fun g hg ↦ by simpa using signlaw ⟨g,hg⟩
    obtain ⟨c,h,eqn⟩ := rational_factor_of_fixed_square prime.pos u ny power fixed
    exact prim c h eqn
  · obtain ⟨v,h,dv,_,fac⟩ := factor_of_sign_multiplier prime.pos u power 1 signlaw
    rw [one_nsmul] at fac
    have split : Splits (openDivisor prime.ne_zero) 2 (jMinus1728 p) := by
      refine ⟨u-v,-h,by rw [map_sub,unit,dv,sub_zero],?_⟩
      rw [fac]
      abel
    obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
    exact (jMinus1728_split_iff prime.pos).mp split ⟨a,by rw [pow_two,← ha]⟩

end OggCES.J0.DyadicCharacter

