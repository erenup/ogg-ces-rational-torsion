import OggCES.CubicRationalFactors
import OggCES.CubicTowerCharacter
import OggCES.OrbitRootNormalization

/-! # Descent of a corrected cubic root to the rational modular function field -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier
open scoped MatrixGroups

theorem corrected_cube {N : ℕ} {f p q : jField N} {x a b : tower}
    (fx : x^3 = fieldEmbedding N f) (ap : a^3 = fieldEmbedding N p)
    (bq : b^3 = fieldEmbedding N q) (i k : ℕ) :
    (x/(a^i*b^k))^3 = fieldEmbedding N (f/(p^i*q^k)) := by
  rw [div_pow,mul_pow,pow_right_comm a i 3,pow_right_comm b k 3,fx,ap,bq,
    map_div₀,map_mul,map_pow,map_pow]

theorem fixed_corrected_at {g : SL(2,ℤ)} {x a b : tower} {u v w : MuThree} {i k : ℕ}
    (law : modularSlash g x = towerScalar u * x)
    (la : modularSlash g a = towerScalar v * a) (lb : modularSlash g b = towerScalar w * b)
    (cancel : u = v^i*w^k) : modularSlash g (x/(a^i*b^k)) = x/(a^i*b^k) := by
  rw [map_div₀,map_mul,map_pow,map_pow,law,la,lb,mul_pow,mul_pow,cancel,map_mul,map_pow,map_pow]
  have comm : (towerScalar v ^ i*a^i)*(towerScalar w ^ k*b^k) =
      (towerScalar v ^ i*towerScalar w ^ k)*(a^i*b^k) := by ring
  rw [comm,mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ (towerScalar_ne_zero _))
    (pow_ne_zero _ (towerScalar_ne_zero _)))]

/-- For a root with rational cube at a level divisible by three,
invariance at the two parabolic generators suffices at the entire level. -/
theorem fixed_of_parabolics {N : ℕ} (pos : 0 < N) (three : 3 ∣ N) {z : jField N} {y : tower}
    (ny : y ≠ 0) (power : y^3 = fieldEmbedding N z)
    (upper : modularSlash (translation N).val y = y)
    (lower : modularSlash (lowerGenerator N).val y = y) : y ∈ slashFixed (Gamma0 N) := by
  obtain ⟨χ,m,period,odd,law⟩ := cubic_tower_character y ny z power
  have trivial (g : Gamma0 N) (fix : modularSlash g.val y = y) : χ g = 1 := by
    apply towerScalar_injective
    apply mul_right_cancel₀ ny
    rw [← law,fix,map_one,one_mul]
  intro g hg
  rw [law ⟨g,hg⟩,ramified_character_formula pos three m.property χ period odd,
    trivial _ upper,trivial _ lower,one_pow,one_pow,one_mul,map_one,one_mul]

/-- A fixed corrected root gives an equality in the rational field with
a nonzero rational scalar and a nonzero rational function. -/
theorem factor_of_corrected_fixed {N : ℕ} (pos : 0 < N) {f p q : jField N} {x a b : tower}
    (nx : x ≠ 0) (na : a ≠ 0) (nb : b ≠ 0) (fx : x^3 = fieldEmbedding N f)
    (ap : a^3 = fieldEmbedding N p) (bq : b^3 = fieldEmbedding N q) (i k : ℕ)
    (fixed : x/(a^i*b^k) ∈ slashFixed (Gamma0 N)) :
    ∃ (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧ f = (c : jField N)*p^i*q^k*h^3 := by
  have ny := div_ne_zero nx (mul_ne_zero (pow_ne_zero i na) (pow_ne_zero k nb))
  have power := corrected_cube fx ap bq i k
  obtain ⟨h,c,nc,fac⟩ := rational_radical_up_to_scalar pos (by decide : 0 < 3) _ ny fixed _ power.symm
  have eqn : f/(p^i*q^k) = (c : jField N)*h^3 := by
    apply Subtype.ext
    exact fac
  have nz (v : tower) (nv : v ≠ 0) (w : jField N) (e : v^3 = fieldEmbedding N w) : w ≠ 0 := by
    intro zero
    exact pow_ne_zero 3 nv (e.trans (by rw [zero,map_zero]))
  have cleared := (div_eq_iff (mul_ne_zero (pow_ne_zero _ (nz a na p ap))
    (pow_ne_zero _ (nz b nb q bq)))).mp eqn
  refine ⟨c,h,nc,?_,cleared.trans (by ring)⟩
  intro zero
  exact nz x nx f fx (by simpa [zero] using cleared)

theorem unramified_cubic_kernel {N : ℕ} (pos : 0 < N) (cop : ¬3 ∣ N) {x : tower}
    (nx : x ≠ 0) (f : jField N) (fx : x^3 = fieldEmbedding N f) :
    ∃ (k : ZMod 3) (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*rationalJ N^k.val*h^3 := by
  obtain ⟨k,law⟩ := unramified_tower_multiplier cop x nx f fx
  have unitCube : (1 : tower)^3 = fieldEmbedding N 1 := by simp
  have fixed : x/((1 : tower)^0*gammaGenerator.value^k.val) ∈ slashFixed (Gamma0 N) := by
    intro g hg
    apply fixed_corrected_at (law ⟨g,hg⟩) (v := 1) (by simp) (gammaGenerator_slash g)
    simp
  obtain ⟨c,h,nc,nh,eqn⟩ := factor_of_corrected_fixed pos nx one_ne_zero gammaGenerator_ne_zero
    fx unitCube (gammaCube_rational N) 0 k.val fixed
  exact ⟨k,c,h,nc,nh,by simpa using eqn⟩

end OggCES.J0.CubicCharacter
