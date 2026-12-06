/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalModularFunctions
import RationalHeckeNorm
import Theorems.Thm_AlgebraicCurve_SemilinearAut_pullbackAlong_smul
import Theorems.Thm_AlgebraicCurve_SemilinearAut_pushforwardAlong_smul
import Theorems.Thm_ModularCurve_arithmeticGalois_smul_heckeAlphaBar
import Theorems.Thm_ModularCurve_arithmeticGalois_smul_heckeBetaBar
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The rational Hecke norm identity

At every good prime the two degeneracy maps commute with coefficient conjugation.
For a rational divisor representing an odd-primary torsion class, this lets the
principal Hecke difference, and then the multiplicative identity, descend to ℚ.
-/

noncomputable section

namespace ModularCurve

open AlgebraicCurve

local notation "Cbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (p : Nat.Primes)

local notation "F₀" => modularFunctionFieldFull N
local notation "FNbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- The pull-push on divisors commutes with coefficient conjugation. -/
theorem primeHeckeDivisor_arithmeticGalois (σ : Gal(Cbar/ℚ)) (D : Divisor Cbar FNbar) :
    primeHeckeDivisor N p (arithmeticGalois F₀ σ • D) =
      arithmeticGalois F₀ σ • primeHeckeDivisor N p D := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hα, hβ, hP, _, _, _⟩ := heckeInputsAlong_of_prime Cbar N p.val
  let := hP
  change Divisor.pushforwardAlong _ hα (Divisor.pullbackAlong _ hβ (_ • D)) =
    _ • Divisor.pushforwardAlong _ hα (Divisor.pullbackAlong _ hβ D)
  rw [SemilinearAut.pullbackAlong_smul _ hβ (arithmeticGalois_smul_heckeBetaBar N p.val σ),
    SemilinearAut.pushforwardAlong_smul _ hα (arithmeticGalois_smul_heckeAlphaBar N p.val σ)]

/-- The geometric Hecke norm is equivariant for the same Galois action. -/
theorem primeHeckeNorm_arithmeticGalois (σ : Gal(Cbar/ℚ)) (f : FNbar) :
    arithmeticGalois F₀ σ • primeHeckeNorm N p f =
      primeHeckeNorm N p (arithmeticGalois F₀ σ • f) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := algebraAlong (heckeAlphaBar Cbar N p.val)
  let a := arithmeticGalois F₀ σ
  let b := arithmeticGalois (modularFunctionFieldFull (N * p.val)) σ
  let α := algebraMap FNbar (modularFunctionFieldBar (N * p.val))
  have comm : α.comp (SemilinearAut.toRingAut a).toRingHom =
      (SemilinearAut.toRingAut b).toRingHom.comp α :=
    RingHom.ext fun x => (arithmeticGalois_smul_heckeAlphaBar N p.val σ x).symm
  have e := Algebra.norm_eq_of_equiv_equiv (SemilinearAut.toRingAut a)
    (SemilinearAut.toRingAut b) comm (heckeBetaBar Cbar N p.val f)
  have e' := congrArg (SemilinearAut.toRingAut a) e
  rw [RingEquiv.apply_symm_apply] at e'
  exact e'.trans (congrArg (Algebra.norm FNbar) (arithmeticGalois_smul_heckeBetaBar N p.val σ f))

/-- The rational Hecke identity for the divisor relation used in Lemma H. Both
the auxiliary function and the multiplicative constant are defined over ℚ. -/
theorem exists_rational_primeHeckeNorm_eq_mul_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    (hpN : ¬ p.val ∣ N) (D : Divisor.degZero (K := Cbar) (F := FNbar))
    (hD : ∀ σ : Gal(Cbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val)
    (a : ℕ) (kill : ℓ ^ a • Pic0.mk D = 0) (m : ℕ) (E : Divisor Cbar FNbar)
    (hE : primeHeckeDivisor N p E = (p.val + 1) • E)
    {f : F₀} (hf : f ≠ 0) (hdiv : ∀ v : Place Cbar FNbar, (m • D.val + E) v = v.ord (ι f)) :
    ∃ g : F₀, g ≠ 0 ∧
      (∀ v : Place Cbar FNbar, (primeHeckeDivisor N p D.val - (p.val + 1) • D.val) v = v.ord (ι g)) ∧
      ∃ c : ℚ, c ≠ 0 ∧ primeHeckeNorm N p (ι f) =
        algebraMap ℚ FNbar c * ((ι f) ^ (p.val + 1) * (ι g) ^ m) := by
  have fixed : ∀ σ : Gal(Cbar/ℚ), σ • (Pic0.mk D : JZero N) = Pic0.mk D := by
    intro σ
    rw [galois_smul_pic0_def, SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (hD σ))
  let C := primeHeckeDivisor N p D.val - (p.val + 1) • D.val
  have hC (σ : Gal(Cbar/ℚ)) : arithmeticGalois F₀ σ • C = C := by
    dsimp only [C]
    rw [smul_sub, ← primeHeckeDivisor_arithmeticGalois, smul_comm, hD]
  have hF : ι f ≠ 0 := (map_ne_zero _).mpr hf
  obtain ⟨w, hw, hord, c₀, hc₀, hnorm⟩ :=
    exists_primeHeckeNorm_eq_mul_pow_of_fixed_primary N p hℓ odd hpN D a kill fixed m E hE hF hdiv
  obtain ⟨g, hg, hG⟩ := exists_rational_function_of_fixed_principal N C ⟨w, hw, hord⟩ hC
  refine ⟨g, hg, hG, ?_⟩
  have hg' : ι g ≠ 0 := (map_ne_zero _).mpr hg
  obtain ⟨u, hu, hwu⟩ := eq_const_mul_of_forall_ord_eq N hw hg' (fun v => (hord v).symm.trans (hG v))
  let b := c₀ * u ^ m
  let U := (ι f) ^ (p.val + 1) * (ι g) ^ m
  have hU : U ≠ 0 := mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hg')
  have eq : primeHeckeNorm N p (ι f) = algebraMap Cbar FNbar b * U := by
    rw [hnorm, hwu]
    simp only [b, U, map_mul, map_pow, mul_pow]
    ring
  have fixedFun (σ : Gal(Cbar/ℚ)) (v : F₀) : arithmeticGalois F₀ σ • ι v = ι v :=
    (mem_range_rationalFunctionHom_iff _ _).mp ⟨v, rfl⟩ σ
  have constFix (σ : Gal(Cbar/ℚ)) : σ b = b := by
    let s := arithmeticGalois F₀ σ
    have uFix : (SemilinearAut.toRingAut s) U = U := by
      dsimp only [U]
      rw [map_mul, map_pow, map_pow, show (SemilinearAut.toRingAut s) (ι f) = _ from fixedFun σ f,
        show (SemilinearAut.toRingAut s) (ι g) = _ from fixedFun σ g]
    have nFix : (SemilinearAut.toRingAut s) (primeHeckeNorm N p (ι f)) = primeHeckeNorm N p (ι f) :=
      (primeHeckeNorm_arithmeticGalois N p σ (ι f)).trans
        (congrArg (primeHeckeNorm N p) (fixedFun σ f))
    have e := congrArg (SemilinearAut.toRingAut s) eq
    rw [nFix, map_mul, uFix, eq] at e
    have z := (mul_right_cancel₀ hU e).symm
    exact (algebraMap Cbar FNbar).injective ((SemilinearAut.smul_algebraMap s b).symm.trans z)
  let : IsAlgClosure ℚ Cbar := ⟨AlgebraicClosure.isAlgClosed _, AlgebraicClosure.isAlgebraic _⟩
  let : Normal ℚ Cbar := IsAlgClosure.normal _ _
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) b).mpr constFix
  have hb : b ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero _ hu)
  refine ⟨c, fun h => hb (hc.symm.trans (h ▸ map_zero _)), ?_⟩
  rw [eq, ← hc]
  have tower := IsScalarTower.algebraMap_apply ℚ Cbar FNbar c
  rw [← tower]

#print axioms exists_rational_primeHeckeNorm_eq_mul_pow

end ModularCurve
