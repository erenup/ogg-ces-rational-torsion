module

public import OggCES.CompactProductFormula
public import OggCES.RationalDivisorDescent

/-! Constants in the kernel of the actual principal-divisor map on the
proper normalized Fourier curve. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry IsDedekindDomain NormalizedCharts GlobalTate WithZero

open scoped Polynomial RatFunc
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable PlaneNormalization.baseTower constantsOnAffine

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "C" => model k N hn
local notation "R" => affineRing k N hn
local notation "S" => reciprocalChart k N hn

local instance : Algebra k K := (field k N hn).toSubalgebra.algebra
local instance : IsDedekindDomain S := chart_dedekind k N hn _ fun h ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)
attribute [local instance] reciprocal_fraction_all

/-- A rational Fourier function gives its intrinsic Weil divisor. -/
def fourierPrincipal : Additive Kˣ →+ Weil C :=
  (principal k N hn).comp ((Units.mapEquiv (modelFunctionField k N hn).symm.toMulEquiv).toAdditive.toAddMonoidHom)

theorem fourierPrincipal_finite (f : Kˣ) (v : HeightOneSpectrum R) :
    fourierPrincipal k N hn (Additive.ofMul f) (finitePoint k N hn v) = -log (v.valuation K f.val) := by
  let u := Units.mapEquiv (modelFunctionField k N hn).symm.toMulEquiv f
  exact (restrict_principal k N hn (Additive.ofMul u) v).trans
    (congrArg (fun t : K ↦ -log (v.valuation K t)) ((modelFunctionField k N hn).apply_symm_apply f.val))

theorem fourierPrincipal_inverse (f : Kˣ) (v : HeightOneSpectrum S) :
    fourierPrincipal k N hn (Additive.ofMul f) (inversePoint k N hn v) = -log (v.valuation K f.val) := by
  let u := Units.mapEquiv (modelFunctionField k N hn).symm.toMulEquiv f
  exact (reciprocal_principal k N hn (Additive.ofMul u) v).trans
    (congrArg (fun t : K ↦ -log (v.valuation K t)) ((modelFunctionField k N hn).apply_symm_apply f.val))

/-- A nonnegative divisor of degree zero vanishes because every closed
point has a strictly positive residue-field degree. -/
theorem effective_degree_zero {d : Weil C} (he : ∀ x, 0 ≤ d x)
    (hd : degree (modelToConstants k N hn) d = 0) : d = 0 := by
  let := BinaryProj.model_proper k N hn
  change ∑ x ∈ d.support, d x • (residueDegree (modelToConstants k N hn) x.val : ℤ) = 0 at hd
  simp only [zsmul_eq_mul] at hd
  ext x
  by_contra hx
  change d x ≠ 0 at hx
  have hs := Finsupp.mem_support_iff.mpr hx
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ ↦ mul_nonneg (he h) (Int.natCast_nonneg _))).mp hd x hs
  exact (mul_ne_zero hx (by exact_mod_cast (residueDegree_positive k (modelToConstants k N hn) x).ne')) zero

theorem fourierPrincipal_effective (f : Kˣ) (hR : f.val ∈ (algebraMap R K).range)
    (hS : f.val ∈ (algebraMap S K).range) : fourierPrincipal k N hn (Additive.ofMul f) = 0 := by
  apply effective_degree_zero
  · intro x
    by_cases h : x.val ∈ Set.range (affineOpen k N hn)
    · obtain ⟨v,rfl⟩ := (in_finite_chart_iff k N hn x).mpr h
      rw [fourierPrincipal_finite,neg_nonneg]
      apply (log_le_iff_le_exp ((map_ne_zero _).mpr f.ne_zero)).mpr
      obtain ⟨r,hr⟩ := hR
      rw [← hr,exp_zero]
      exact v.valuation_le_one r
    · obtain ⟨v,rfl⟩ := exists_inversePoint k N hn x h
      rw [fourierPrincipal_inverse,neg_nonneg]
      apply (log_le_iff_le_exp ((map_ne_zero _).mpr f.ne_zero)).mpr
      obtain ⟨s,hs⟩ := hS
      rw [← hs,exp_zero]
      exact v.valuation_le_one s
  · exact principal_divisor_degree_zero k N hn _

theorem regular_of_fourierPrincipal_zero (f : Kˣ) (h : fourierPrincipal k N hn (Additive.ofMul f) = 0) :
    f.val ∈ (algebraMap R K).range ∧ f.val ∈ (algebraMap S K).range := by
  constructor
  · apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have hz := DFunLike.congr_fun h (finitePoint k N hn v)
    rw [fourierPrincipal_finite,Finsupp.zero_apply,neg_eq_zero] at hz
    simpa using le_exp_of_log_le (le_of_eq hz)
  · apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have hz := DFunLike.congr_fun h (inversePoint k N hn v)
    rw [fourierPrincipal_inverse,Finsupp.zero_apply,neg_eq_zero] at hz
    simpa using le_exp_of_log_le (le_of_eq hz)

private theorem constant_mem_finite (c : k) : algebraMap k K c ∈ (algebraMap R K).range := by
  refine ⟨algebraMap k R c,?_⟩
  exact polynomialBase_C k N hn c

/-- A rational function regular on both charts equals its value at the
Tate section. This holds for every level and every characteristic-zero
field of constants. -/
theorem regular_eq_constant {f : K} (hR : f ∈ (algebraMap R K).range) (s : S) (hs : algebraMap S K s = f) :
    f = algebraMap k K (InfinitySection.evaluate k N hn s) := by
  let ev := InfinitySection.evaluate k N hn
  let c := ev s
  let t := s - algebraMap k S c
  have ht : algebraMap S K t = f - algebraMap k K c := by
    exact ((algebraMap S K).map_sub s (algebraMap k S c)).trans (congrArg (· - algebraMap k K c) hs)
  by_contra neq
  have nz : f - algebraMap k K c ≠ 0 := sub_ne_zero.mpr neq
  let g := Units.mk0 (f - algebraMap k K c) nz
  have h := fourierPrincipal_effective k N hn g
    ((algebraMap R K).range.sub_mem hR (constant_mem_finite k N hn c)) ⟨t,ht⟩
  let I := RingHom.ker ev.toRingHom
  have hm : I.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom (fun a ↦ ⟨algebraMap k S a, ev.commutes a⟩)
  have nf : ¬IsField S := chart_not_isField _ fun h ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)
  let w : HeightOneSpectrum S := ⟨I,hm.isPrime,fun e ↦ nf (Ring.isField_iff_maximal_bot.mpr (e ▸ hm))⟩
  have low : w.valuation K g.val < 1 := by
    change w.valuation K (f - algebraMap k K c) < 1
    rw [← ht,w.valuation_lt_one_iff_mem]
    change ev (s - algebraMap k S c) = 0
    rw [map_sub,ev.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hw := DFunLike.congr_fun h (inversePoint k N hn w)
  rw [fourierPrincipal_inverse,Finsupp.zero_apply,neg_eq_zero] at hw
  have hlog := (WithZero.log_lt_log ((map_ne_zero _).mpr g.ne_zero) one_ne_zero).mpr low
  simp [hw] at hlog

/-- The actual principal Weil divisor is zero exactly on constants, as
required for descent of rational divisor classes at the rational cusp. -/
theorem fourierPrincipal_kernel (f : Kˣ) :
    fourierPrincipal k N hn (Additive.ofMul f) = 0 ↔ ∃ c : k, f.val = algebraMap k K c := by
  constructor
  · intro h
    obtain ⟨hR,s,hs⟩ := regular_of_fourierPrincipal_zero k N hn f h
    exact ⟨_,regular_eq_constant k N hn hR s hs⟩
  · rintro ⟨c,h⟩
    apply fourierPrincipal_effective k N hn
    · exact h ▸ constant_mem_finite k N hn c
    · exact ⟨algebraMap k S c,h.symm⟩

end OggCES.J0.CompactWeil
