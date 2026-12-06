import OggCES.GammaOneHeckePolarDivisor
import OggCES.GammaOneHeckeCuspDivisors
import OggCES.GammaOneCompactHeckeRelation

/-! # Reduction of the prime-level cusp identity to transitivity on the remaining cusps -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

local notation "C" => AlgebraicClosure ℚ
variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime] [Fact ℓ.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "F" => x1FunctionField N

/-- Membership in the actual geometric diamond orbit of the width-one rational cusp. -/
def inInfinityOrbit (N : ℕ) [NeZero N] (v : GeometricPlace N) : Prop :=
  ∃ d : (ZMod N)ˣ, v = Diamond.pointAction N d • infinityPlace N

/-- If the other cusps form one Galois orbit, the cusp identity holds for every
invariant cuspidal divisor. The proof uses the full polar divisor with its actual widths. -/
theorem theta_zero_of_transitive_complement (good : r.Coprime N)
    (trans : ∀ v w : GeometricPlace N, v.ord (geometricJ N) < 0 → w.ord (geometricJ N) < 0 →
      ¬ inInfinityOrbit N v → ¬ inInfinityOrbit N w → ∃ σ : GaloisGroup, arithmeticGalois F σ • v = w)
    (D : Divisor C E) (atOpen : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → D v = 0)
    (fixed : ∀ σ : GaloisGroup, arithmeticGalois F σ • D = D) : theta good D = 0 := by
  classical
  by_cases others : ∃ v : GeometricPlace N, v.ord (geometricJ N) < 0 ∧ ¬ inInfinityOrbit N v
  · obtain ⟨v,poleV,outV⟩ := others
    let P := jPoleDivisor N
    let m := P v
    let k := D v
    let A := m • D - k • P
    have positive : 0 < m := by
      change 0 < jPoleDivisor N v
      rw [jPoleDivisor_apply]
      omega
    have constant (B : Divisor C E) (hB : ∀ σ : GaloisGroup, arithmeticGalois F σ • B = B)
        {w : GeometricPlace N} (σ : GaloisGroup) (e : arithmeticGalois F σ • v = w) : B w = B v := by
      calc
        _ = (arithmeticGalois F σ • B) w := DFunLike.congr_fun (hB σ).symm w
        _ = _ := e ▸ SemilinearAut.divisor_smul_apply_smul (arithmeticGalois F σ) B v
    have support (w : GeometricPlace N) (hw : w ∈ A.support) : inInfinityOrbit N w := by
      by_contra outW
      apply Finsupp.mem_support_iff.mp hw
      change (m • D - k • P) w = 0
      rw [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,zsmul_eq_mul,zsmul_eq_mul,
        Int.cast_id,Int.cast_id]
      by_cases poleW : w.ord (geometricJ N) < 0
      · obtain ⟨σ,e⟩ := trans v w poleV poleW outV outW
        rw [constant D fixed σ e,constant P jPoleDivisor_galois σ e]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · have pw : P w = 0 := (jPoleDivisor_apply w).trans (max_eq_right (by omega))
        rw [pw,atOpen w (le_of_not_gt poleW),mul_zero,mul_zero,sub_zero]
    have zero := theta_zero_of_diamond_infinity_support good A support
    change theta good (m • D - k • P) = 0 at zero
    rw [map_sub,map_zsmul,map_zsmul,show theta good P = 0 from theta_jPoleDivisor good,zsmul_zero,sub_zero] at zero
    ext w
    have coeff := DFunLike.congr_fun zero w
    change m * (theta good D) w = 0 at coeff
    exact (mul_eq_zero.mp coeff).resolve_left positive.ne'
  · apply theta_zero_of_diamond_infinity_support good D
    intro w hw
    have pole : w.ord (geometricJ N) < 0 := by
      by_contra! h
      exact Finsupp.mem_support_iff.mp hw (atOpen w h)
    by_contra outside
    exact others ⟨w,pole,outside⟩

/-- With a single complementary Galois orbit, the two inputs for the open-divisor
prime step are its transitivity and torsion of the invariant cuspidal divisor classes. -/
theorem prime_step_of_transitive_complement (good : r.Coprime N) (different : r ≠ ℓ)
    (trans : ∀ v w : GeometricPlace N, v.ord (geometricJ N) < 0 → w.ord (geometricJ N) < 0 →
      ¬ inInfinityOrbit N v → ¬ inInfinityOrbit N w → ∃ σ : GaloisGroup, arithmeticGalois F σ • v = w)
    (manin : ∀ B : invariantPoleDivisors N, IsOfFinAddOrder (Pic0.mk B.val)) (f : Fˣ)
    (orders : OpenDivisible N ℓ f) : ∀ n > 0, Fourier.pattern N ℓ (.ofMul f) (n*r) =
      Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) n :=
  prime_step_of_cusp_action good different manin
    (fun B ↦ theta_zero_of_transitive_complement good trans B.val.val B.property.1 B.property.2) f orders

end OggCES.J1.HeckeRelation

