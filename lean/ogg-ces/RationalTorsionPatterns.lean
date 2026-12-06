/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalFourierPatterns
import RationalFourierTorsion

/-!
# The Euler pattern of a function representing a rational primary torsion class

For each Galois-fixed class on the modular Jacobian the exponents modulo ℓ
of a function cutting out its torsion multiple depend only on the part of
the index supported on the level. The same function works at every good prime.
-/

noncomputable section

namespace OggCES.J0.RationalFourier

open IntegralFourier ModularCurve Weierstrass AlgebraicCurve

local notation "Qbar" => AlgebraicClosure ℚ

/-- The normalized p-adic Euler exponents of an integral modular function. -/
def fourierPattern (p N : ℕ) [Fact p.Prime] : Functions N →+ (ℕ → ZMod p) :=
  (Weierstrass.pattern p).comp ((padic p).comp (fourier N))

private theorem constant_pattern (p N : ℕ) [Fact p.Prime] (c : ℚˣ) :
    fourierPattern p N (Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)) = 0 := by
  let q : ℚ := c.val
  have num : (q.num : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr c.ne_zero)
  have den : (q.den : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  let constant (b : ℤ_[p]) (hb : b ≠ 0) :=
    seriesUnit (PowerSeries.C b) ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hb)
  let u := (padic p) (fourier N
    (Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)))
  have ratio : u.toMul = constant q.num num / constant q.den den := by
    apply Units.ext
    change specialize ℤ_[p] (q : K) =
      algebraMap (Series p) _ (PowerSeries.C (q.num : ℤ_[p])) /
        algebraMap (Series p) _ (PowerSeries.C (q.den : ℤ_[p]))
    rw [map_ratCast, Rat.cast_def]
    congr 1 <;> simp
  change EulerRoot.pattern p (unitPart u.toMul).val = 0
  have norm (b : ℤ_[p]) (hb : b ≠ 0) : unitPart (constant b hb) = 1 := unitPart_constant b hb
  rw [ratio, map_div, norm _ num, norm _ den, div_one]
  exact (EulerRoot.padic_root_iff_pattern_zero p 1 (by simp)).mp ⟨1, by simp⟩

local instance (r : Nat.Primes) : Fact r.val.Prime := ⟨r.property⟩

private theorem pattern_equation (ℓ N : ℕ) [Fact ℓ.Prime] [NeZero N]
    (a : ℕ) (ha : 0 < a) (r : Nat.Primes) (f g : (jField N)ˣ) (c : ℚˣ)
    (product : ∀ ζ : Qbarˣ, IsPrimitiveRoot (ζ : Qbar) r.val →
      (∏ n ∈ Finset.range r.val, qTwist (ζ ^ n) (geometric N f.val : LaurentSeries Qbar)) *
          qExpand Qbar r.val (qExpand Qbar r.val (geometric N f.val : LaurentSeries Qbar)) =
        qExpand Qbar r.val
          ((algebraMap ℚ (modularFunctionFieldBar N) c.val *
              (geometric N f.val ^ (r.val + 1) * geometric N g.val ^ (ℓ ^ a)) :
            modularFunctionFieldBar N) : LaurentSeries Qbar)) :
    let e := fourierPattern ℓ N (Additive.ofMul f)
    ∀ n, patternU r.val e n + patternB r.val e n = e n + (r.val : ZMod ℓ) * e n := by
  let C := Units.map (algebraMap ℚ (jField N)).toMonoidHom c
  let h := C * (f ^ (r.val + 1) * g ^ (ℓ ^ a))
  let embed := Units.map (jField N).subtype.toMonoidHom
  have hc : (geometric N).comp (algebraMap ℚ (jField N)) =
      algebraMap ℚ (modularFunctionFieldBar N) := Subsingleton.elim _ _
  have value : geometric N h.val = algebraMap ℚ (modularFunctionFieldBar N) c.val *
      (geometric N f.val ^ (r.val + 1) * geometric N g.val ^ (ℓ ^ a)) := by
    simp only [h, C, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
      map_mul, map_pow]
    exact congrArg (fun z => z * _) (DFunLike.congr_fun hc c.val)
  have norms := padic_hecke_of_fourier_product ℓ r.val (embed f) (embed h) (by
    intro ζ hζ
    change qExpand Qbar r.val (coeffEmb Qbar (laurent h.val.val)) =
      (∏ n ∈ Finset.range r.val, qTwist (ζ ^ n) (coeffEmb Qbar (laurent f.val.val))) *
        qExpand Qbar r.val (qExpand Qbar r.val (coeffEmb Qbar (laurent f.val.val)))
    rw [← coe_geometric, value, ← coe_geometric]
    exact (product ζ hζ).symm)
  let E := fourierPattern ℓ N
  have relation : E (Additive.ofMul h) =
      patternU r.val (E (Additive.ofMul f)) + patternB r.val (E (Additive.ofMul f)) :=
    (congrArg (fun z => Weierstrass.pattern ℓ (Additive.ofMul z)) norms).trans
      (pattern_heckeFrac r.val r.property _ _)
  have add_h : Additive.ofMul h = Additive.ofMul C +
      ((r.val + 1) • Additive.ofMul f + ℓ ^ a • Additive.ofMul g) := rfl
  have vanishes : ℓ ^ a • E (Additive.ofMul g) = 0 := by
    ext n
    change ℓ ^ a • E (Additive.ofMul g) n = (0 : ZMod ℓ)
    simp [nsmul_eq_mul, ha.ne']
  rw [add_h, map_add, map_add, map_nsmul, map_nsmul, show E (Additive.ofMul C) = 0
    from constant_pattern ℓ N c, zero_add, vanishes, add_zero] at relation
  dsimp only
  intro n
  have eq := congrFun relation.symm n
  simpa only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, add_comm ((r.val : ZMod ℓ) * _)] using eq

/-- For any rational odd-primary torsion point on the actual level-N
Jacobian, the normalized exponents of a single representing function depend
only on prime factors dividing N, with their multiplicities. -/
theorem exists_levelPart_pattern_of_primary_point (N : ℕ) [NeZero N] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (odd : 2 < ℓ) (x : JZero N)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    letI : Fact ℓ.Prime := ⟨hℓ⟩
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N),
      Pic0.mk D = x ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois (modularFunctionFieldFull N) σ • D.val = D.val) ∧
      ∃ f : (jField N)ˣ,
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ a • D.val) v = v.ord (geometric N f.val)) ∧
        ∀ n > 0, fourierPattern ℓ N (Additive.ofMul f) n =
          fourierPattern ℓ N (Additive.ofMul f) (levelPart N n) := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hzero : a = 0
  · subst a
    have hx : x = 0 := by simpa only [pow_zero, one_smul] using kill
    subst x
    refine ⟨0, ?_, ?_, 1, ?_, ?_⟩
    · rfl
    · intro σ
      exact smul_zero _
    · intro v
      simp
    · intro n _
      change fourierPattern ℓ N 0 n = fourierPattern ℓ N 0 (levelPart N n)
      rw [map_zero]
      rfl
  have ha : 0 < a := Nat.pos_of_ne_zero hzero
  obtain ⟨D, hD, hfixed, f, nf, divf, hecke⟩ :=
    exists_fourier_functions_of_primary_point N hℓ odd x fixed a kill
  refine ⟨D, hD, hfixed, Units.mk0 f nf, divf, ?_⟩
  apply hecke_pattern_levelPart
  intro r hr good n _
  obtain ⟨g, ng, _, c, nc, eq⟩ := hecke ⟨r, hr⟩ good
  exact pattern_equation ℓ N a ha ⟨r, hr⟩ (Units.mk0 f nf) (Units.mk0 g ng) (Units.mk0 c nc) eq n

end OggCES.J0.RationalFourier
