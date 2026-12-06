import OggCES.QuadraticUnitWitness

/-! # Removing quadratic sign and tame multipliers in the full modular-function tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter PadicDisc

/-- Dividing by the explicit square root of j−1728 removes the sign.
The remaining scalar is rational. -/
theorem rational_factor_of_sign {N : ℕ} (np : 0<N) (f : Functions N) {x : tower}
    (power : x^2=fieldEmbedding N f.toMul.val) (k : ℕ)
    (law : ∀ g : Gamma0 N, modularSlash g.val x=(signCharacter tower g.val:tower)^k*x) :
    ∃ (c : ℚˣ) (h : Functions N), f =
      Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+k • jMinus1728 N+2 • h := by
  let a := gammaThreeTower
  let j := jMinus1728 N
  have ax : a^2=fieldEmbedding N j.toMul.val := gammaThreeTower_sq N
  have na : a≠0 := fun z ↦ (map_ne_zero _).mpr j.toMul.ne_zero (ax.symm.trans (by rw [z]; norm_num))
  have nx : x≠0 := fun z ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [z]; norm_num))
  have fixed : x/a^k∈slashFixed (Gamma0 N) := by
    intro g hg
    rw [map_div₀,map_pow,law ⟨g,hg⟩,show modularSlash g a = _ from gammaThreeTower_transform g,
      mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (signCharacter tower g).ne_zero)]
  have pow' : (x/a^k)^2=fieldEmbedding N (f-k • j).toMul.val := by
    have val : (f-k • j).toMul.val=f.toMul.val/j.toMul.val^k := by simp [toMul_sub,toMul_nsmul]
    rw [val,div_pow,pow_right_comm a k 2,power,ax,map_div₀,map_pow]
  obtain ⟨c,h,e⟩ := rational_factor_of_fixed_square np (f-k • j) (div_ne_zero nx (pow_ne_zero _ na)) pow' fixed
  refine ⟨c,h,?_⟩
  change f=_+k • j+2 • h
  calc
    f = (f-k • j)+k • j := (sub_add_cancel _ _).symm
    _ = _ := by rw [e]; abel

/-- With a single nontrivial quadratic character of a cyclic diagonal
group, every tower square is a product of a rational constant, a rational
square, and at most one copy each of the tame unit and j−1728. -/
theorem tower_factorization_of_tame_generator {N : ℕ} [IsCyclic (ZMod N)ˣ] (np : 0<N)
    (odd : Odd N) (U : Functions N) {y : tower} (e : ℕ) (θ : (ZMod N)ˣ →* towerˣ)
    (py : y^2=fieldEmbedding N U.toMul.val) (nt : θ≠1) (sq : ∀ d, θ d^2=1)
    (lawY : ∀ g : Gamma0 N, modularSlash g.val y=(signCharacter tower g.val:tower)^e*(θ (diagonalUnit N g):tower)*y)
    (f : Functions N) {x : tower} (power : x^2=fieldEmbedding N f.toMul.val) :
    ∃ (δ k : ℕ) (c : ℚˣ) (h : Functions N), δ≤1 ∧ k≤1 ∧
      f=Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)+δ • U+k • jMinus1728 N+2 • h := by
  have nx : x≠0 := fun z ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [z]; norm_num))
  obtain ⟨k,ψ,small,_,qs,lawX⟩ := tower_multiplier_odd_level np odd nx _ power
  rcases quadratic_eq_one_or_generator ψ θ nt qs sq with tr | eqn
  · obtain ⟨c,h,fac⟩ := rational_factor_of_sign np f power k
      (fun g ↦ by simpa only [tr,MonoidHom.one_apply,Units.val_one,mul_one] using lawX g)
    exact ⟨0,k,c,h,by decide,small,by simpa only [zero_nsmul,add_zero] using fac⟩
  · have pp : (x*y)^2=fieldEmbedding N (f+U).toMul.val := by
      change (x*y)^2=fieldEmbedding N (f.toMul.val*U.toMul.val)
      rw [mul_pow,power,py,map_mul]
    have lawXY (g : Gamma0 N) : modularSlash g.val (x*y)=(signCharacter tower g.val:tower)^(k+e)*(x*y) := by
      rw [map_mul,lawX,lawY,eqn,pow_add]
      have ss : (θ (diagonalUnit N g):tower)^2=1 := congrArg Units.val (sq _)
      linear_combination (signCharacter tower g.val:tower)^k*(signCharacter tower g.val:tower)^e*x*y*ss
    obtain ⟨c,h,fac⟩ := rational_factor_of_sign np (f+U) pp (k+e) lawXY
    let j := jMinus1728 N
    let t := (k+e)/2
    let r := (k+e)%2
    have euclid : k+e = r+2*t := (Nat.mod_add_div (k+e) 2).symm
    have js : (k+e) • j=r • j+2 • (t • j) := by
      conv_lhs => rw [euclid,add_nsmul,mul_smul]
    refine ⟨1,r,c,h+t • j-U,by decide,Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<2)),?_⟩
    change f= _+1 • U+r • j+2 • _
    change f+U=_+(k+e) • j+2 • h at fac
    rw [js] at fac
    calc
      f = (f+U)-U := (add_sub_cancel_right _ _).symm
      _ = _ := by rw [fac,one_nsmul]; abel

end OggCES.J0.DyadicCharacter

