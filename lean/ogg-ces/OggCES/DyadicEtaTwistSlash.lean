import OggCES.DyadicEtaTwistTower
import OggCES.TowerInteriorGerms

/-! # The quartic character of a weight-zero eta twist on the full tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter UpperHalfPlane ModularForm CongruenceFourier CongruenceSubgroup
  CubicCharacter RationalTranslation
open scoped MatrixGroups Topology

def gammaAtDivisor {N d : ℕ} (level : d ∣ N) : Gamma0 N →* Gamma0 d :=
  Subgroup.inclusion (by
    intro g hg
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
    exact (Int.natCast_dvd_natCast.mpr level).trans hg)

def divisorMultiplier {N : ℕ} (d : LevelDivisors N) : Gamma0 N →* ℂˣ :=
  letI : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  (etaCubeJacobiCharacter d.val).comp (gammaAtDivisor (Nat.dvd_of_mem_divisors d.property))

def twistCharacter (N : ℕ) (c : ℕ → ℤ) : Gamma0 N →* ℂˣ where
  toFun g := ∏ d : LevelDivisors N, (divisorMultiplier d g)^(-c d.val)
  map_one' := by simp
  map_mul' g h := by simp only [map_mul,mul_zpow,Finset.prod_mul_distrib]

theorem etaTwist_transform {N : ℕ} (odd : Odd N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) (z : ℍ) :
    etaTwist N c (g.val • z) = (twistCharacter N c g : ℂ) * etaTwist N c z := by
  have term (d : LevelDivisors N) : cubeEta d.val (g.val • z) =
      (divisorMultiplier d g : ℂ) * cubeEta d.val z := by
    let : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
    have lev := Nat.dvd_of_mem_divisors d.property
    exact eta_cube_jacobi_transformation (odd.of_dvd_nat lev) (gammaAtDivisor lev g) z
  have shape (w : ℍ) : etaTwist N c w = ∏ d : LevelDivisors N, cubeEta d.val w ^ (-c d.val) := by
    rw [etaTwist_eq_product c weight]
    exact (Finset.prod_coe_sort (s:=N.divisors) (f:=fun d : ℕ ↦ cubeEta d w ^ (-c d))).symm
  rw [shape,shape]
  change _ = ((∏ d : LevelDivisors N, (divisorMultiplier d g)^(-c d.val) : ℂˣ) : ℂ) * _
  simp only [term,mul_zpow,Finset.prod_mul_distrib,Units.coe_prod,Units.val_zpow_eq_zpow_val]

private theorem zpow_four {u : ℂˣ} (h : u^4=1) (n : ℤ) : (u^n)^4=1 := by
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,h,one_zpow]

theorem divisorMultiplier_four {N : ℕ} (d : LevelDivisors N) (g : Gamma0 N) :
    (divisorMultiplier d g)^4 = 1 := by
  let : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  let a := gammaAtDivisor (Nat.dvd_of_mem_divisors d.property) g
  have quart : (etaSixCharacter a.val)^4 = 1 := by
    apply Units.ext
    change (Complex.I^(quarticExponent a.val).val)^4 = 1
    rw [pow_right_comm,show Complex.I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,one_pow]
  have sq := jacobiUnits_sq ℂ (diagonalUnit d.val a)
  change ((etaSixCharacter a.val)^((1-(d.val:ℤ))/2) * jacobiUnits d.val ℂ (diagonalUnit d.val a)) ^ 4 = 1
  rw [mul_pow,zpow_four quart,one_mul,show 4=2*2 by decide,pow_mul,sq,one_pow]

theorem twistCharacter_four {N : ℕ} (c : ℕ → ℤ) (g : Gamma0 N) : (twistCharacter N c g)^4=1 := by
  change (∏ d : LevelDivisors N, (divisorMultiplier d g)^(-c d.val))^4 = 1
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun d _ ↦ zpow_four (divisorMultiplier_four d g) _

/-- A complex fourth root multiplier defines an algebraic constant of the tower. -/
def twistScalar {N : ℕ} (c : ℕ → ℤ) (g : Gamma0 N) : algebraicClosure ℚ ℂ :=
  ⟨(twistCharacter N c g : ℂ),by
    have h : (twistCharacter N c g : ℂ)^4=1 := congrArg Units.val (twistCharacter_four c g)
    obtain ⟨i,_,e⟩ := (phase_primitive (r:=4) (by decide)).eq_pow_of_pow_eq_one h
    rw [← e]
    exact (algebraicClosure ℚ ℂ).pow_mem (algebraicPhase 4).property i⟩

/-- Geometric slash by any element of Γ₀(N) acts on the actual Fourier
tower by the constant with the explicit product of Jacobi multipliers. -/
theorem twistGenerator_slash {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) :
    modularSlash g.val (twistGenerator np odd c w).value =
      (constantGenerator (twistScalar c g)).value * (twistGenerator np odd c w).value := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (interiorGerm z).injective
  rw [modularSlash_value,map_mul,interiorGerm_generator,interiorGerm_generator,interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro q
  change ((twistGenerator np odd c w).slash g.val).f (ofComplex q) = (twistCharacter N c g : ℂ)*etaTwist N c (ofComplex q)
  simp only [TowerGenerator.slash_f,SL_slash_apply,neg_zero,zpow_zero,mul_one]
  exact etaTwist_transform odd c w g (ofComplex q)

end OggCES.J0.DyadicCharacter

