import OggCES.EvenTwistRaise
import OggCES.ParabolicFieldNorm
import OggCES.RationalTowerSquareNormalization

/-! # Descent along `z ↦ 2z` at levels `2L`, `L` odd (paper, Lemma N2)

Let `g` be a twisted function at level `2L` whose binary pattern vanishes at the odd
indices, and `x(z) = g(z/2)`. For each of the three coset representatives `ρ` of
`Γ₀(L) ∩ Γ⁰(2)` in `Γ₀(L)` (`1`, `T`, and an Atkin–Lehner matrix) the quotient
`x|ρ / x` is a square in the tower: for `T` by Lemma U2, for elements of
`Γ₀(L) ∩ Γ⁰(2)` because they act by roots of unity, and the Atkin–Lehner matrix is a
product of these. Hence `n = ∏ x|ρ` is `x³` times a square, so `x = n` times a
square, while `n⁸` is the field norm of the rational function `g⁸`. After
normalizing the leading coefficient, `n` is a rational eigenfunction at the odd level
`L`, and Step 6 of Lemma D2 gives the pattern identity. The index three is odd, so no
cohomological input is needed. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix UpperHalfPlane WithZero ModularGroup CongruenceFourier CongruenceSubgroup CubicCharacter
  CubicDescent DyadicCohomology IntegralFourier FourierDivisor PadicDisc ParabolicNorm
open scoped MatrixGroups
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

/-- `x|g / x` is a square in the congruence tower. -/
def SquareClass (x : tower) (g : SL(2,ℤ)) : Prop := ∃ s : tower, modularSlash g x = s^2 * x

theorem SquareClass.mul {x : tower} {g h : SL(2,ℤ)} (hg : SquareClass x g) (hh : SquareClass x h) :
    SquareClass x (g*h) := by
  obtain ⟨s, hs⟩ := hg
  obtain ⟨t, ht⟩ := hh
  refine ⟨modularSlash h s * t, ?_⟩
  rw [modularSlash_mul, hs, map_mul, map_pow, ht]
  ring

theorem SquareClass.one (x : tower) : SquareClass x 1 := ⟨1, by rw [modularSlash_one]; ring⟩

theorem fieldEmbedding_rational {N : ℕ} (np : 0 < N) (F : jField N) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (fieldEmbedding N F).val = (fieldEmbedding N F).val := by
  apply rational_coefficients_of_galois_fixed _ σ
  intro τ
  apply Subtype.ext
  rw [towerGalois_val]
  exact ((gammaZero_rational_fixed np _).mpr ⟨F, rfl⟩).2 τ

theorem constantGenerator_mul (a b : algebraicClosure ℚ ℂ) :
    (constantGenerator a).value * (constantGenerator b).value = (constantGenerator (a*b)).value := by
  apply Subtype.ext
  rw [Subfield.coe_mul, constantGenerator_val, constantGenerator_val, constantGenerator_val, ← map_mul]
  rfl

theorem constantGenerator_ne {c : algebraicClosure ℚ ℂ} (nc : (c : ℂ) ≠ 0) : (constantGenerator c).value ≠ 0 :=
  tower_constant_ne_zero nc

theorem exists_constant_sqrt (c : algebraicClosure ℚ ℂ) :
    ∃ s : algebraicClosure ℚ ℂ, s * s = c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) (n := 2) (by decide)
  have alg : z ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2)
      (by rw [hz]; exact mem_algebraicClosure_iff.mp c.property))
  exact ⟨⟨z, alg⟩, Subtype.ext (by rw [← hz, pow_two]; rfl)⟩

/-- Rational coefficients of a `2^k`-th power give rational coefficients after
dividing by a nonzero constant. -/
theorem normalize_rational_pow (k : ℕ) : ∀ (y : tower), y ≠ 0 →
    (∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ (y^(2^k)).val = (y^(2^k)).val) →
    ∃ c : algebraicClosure ℚ ℂ, (c : ℂ) ≠ 0 ∧
      ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ (y / (constantGenerator c).value).val =
        (y / (constantGenerator c).value).val := by
  induction k with
  | zero =>
    intro y _ fixed
    refine ⟨1, one_ne_zero, fun σ ↦ ?_⟩
    have e : (constantGenerator (1 : algebraicClosure ℚ ℂ)).value = 1 := by
      apply Subtype.ext
      rw [constantGenerator_val]
      simp
    rw [e, div_one]
    simpa using fixed σ
  | succ k ih =>
    intro y ny fixed
    have fixed2 : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ ((y^2)^(2^k)).val = ((y^2)^(2^k)).val := by
      intro σ
      rw [← pow_mul, ← pow_succ']
      exact fixed σ
    obtain ⟨c₁, nc₁, rat₁⟩ := ih (y^2) (pow_ne_zero _ ny) fixed2
    obtain ⟨s, hs⟩ := exists_constant_sqrt c₁
    have ns : (s : ℂ) ≠ 0 := fun e ↦ nc₁ (by rw [← hs]; simp [e])
    have nS := constantGenerator_ne ns
    have sq : (y / (constantGenerator s).value)^2 = y^2 / (constantGenerator c₁).value := by
      rw [div_pow, pow_two (constantGenerator s).value, constantGenerator_mul, hs]
    obtain ⟨c₂, nc₂, rat₂⟩ := normalize_rational_square (y / (constantGenerator s).value)
      (div_ne_zero ny nS) (fun σ ↦ by
        have := rat₁ σ
        rw [← sq] at this
        change coefficientEquiv σ ((y / (constantGenerator s).value)^2).val = _ at this
        exact this)
    refine ⟨s * c₂, mul_ne_zero ns nc₂, fun σ ↦ ?_⟩
    rw [← constantGenerator_mul, ← div_div]
    exact rat₂ σ

theorem towerDivide_constant {r : ℕ} (hr : 0 < r) (c : Mu) :
    towerDivide hr (towerMu c).val = (towerMu c).val := by
  apply Subtype.ext
  change divideHahn hr (towerMu c).val.val = (towerMu c).val.val
  rw [towerMu_expansion]
  exact HahnSeries.embDomainRingHom_C ..

theorem towerMultiply_constantGenerator {r : ℕ} (hr : 0 < r) (c : algebraicClosure ℚ ℂ) :
    towerMultiply hr (constantGenerator c).value = (constantGenerator c).value := by
  rw [towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  rw [TowerGenerator.multiply_function]
  rfl

/-- The field norm along `z ↦ 2z` from level `2L`, `L` odd, as a product of branches. -/
theorem norm_of_branches_two {L : ℕ} (lp : 0 < L) (cop : Nat.Coprime 2 L) (G : Functions (2*L)) :
    fieldEmbedding L (fieldNorm lp (Fact.out : Nat.Prime 2) G).toMul.val =
      ∏ i : Option (ZMod 2), modularSlash (representative cop i)
        (towerDivide two_pos (fieldEmbedding (2*L) G.toMul.val)) := by
  have hr : Nat.Prime 2 := Fact.out
  let A := GlobalTate.field ℚ L lp.ne'
  let B := GlobalTate.field ℚ (2*L) (Nat.mul_pos hr.pos lp).ne'
  let := (Degeneracy.inclusion lp.ne' (Nat.mul_pos hr.pos lp).ne' hr.ne_zero (dvd_refl (2*L))).toAlgebra
  let : FiniteDimensional A B :=
    (Degeneracy.finite_separable lp.ne' (Nat.mul_pos hr.pos lp).ne' hr.ne_zero (dvd_refl (2*L))).1
  let : Algebra.IsSeparable A B :=
    (Degeneracy.finite_separable lp.ne' (Nat.mul_pos hr.pos lp).ne' hr.ne_zero (dvd_refl (2*L))).2
  let x := Degeneracy.fourierEquiv (Nat.mul_pos hr.pos lp).ne' G.toMul.val
  have size : Fintype.card (Option (ZMod 2)) = indexAt L 2 := by
    have nd : ¬ 2 ∣ L := fun h ↦ by
      have := Nat.Coprime.eq_one_of_dvd cop h
      omega
    simp [indexAt, nd]
  have prod := HeckeBranches.norm_product (K:=A) (L:=B) (embed lp) (fun i ↦ branch lp hr.pos (representative cop i))
    (fun i ↦ branch_restrict lp hr.pos (representative_mem cop i)) (good_injective lp cop)
    (size.trans (degree_dilation lp hr).symm) x
  calc fieldEmbedding L (fieldNorm lp hr G).toMul.val = embed lp (Algebra.norm A x) := rfl
    _ = ∏ i, branch lp hr.pos (representative cop i) x := prod
    _ = _ := Finset.prod_congr rfl fun i _ ↦ by
        change modularSlash (representative cop i) (towerDivide hr.pos (fieldEmbedding _
          ((Degeneracy.fourierEquiv _).symm ((Degeneracy.fourierEquiv _) _)))) = _
        rw [RingEquiv.symm_apply_apply]

end OggCES.J0.DyadicCharacter
