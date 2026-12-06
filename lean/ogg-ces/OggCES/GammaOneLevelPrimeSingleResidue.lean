import OggCES.GammaOneLevelPrimeUnitPatterns

/-! # Normalization of an open-divisible function at all nonzero residues -/

noncomputable section
namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "P" => Fourier.pattern p p

/-- After division by a rational modular unit the only remaining nonzero
residue pair is ±1, where the exponent equals the quadratic moment. -/
theorem concentrate_at_first_residue (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    let a := ∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i
    ∃ g : Fˣ, OpenDivisible p p g ∧ ∀ n > 0, ¬p∣n →
      P (.ofMul g) n = if representative p n=1 then a else 0 := by
  classical
  let a := ∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i
  let c (i : ℕ) := P (.ofMul f) i - if i=1 then a else 0
  have hi : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have cancel : ∑ i ∈ indices p, (i : ZMod p)^2*c i = 0 := by
    simp only [c,mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
    simp [mul_ite,hi,a]
  obtain ⟨u,unit,pat⟩ := (level_prime_unit_realization_iff large c).mpr cancel
  let g := f/u
  have ordf (w : GeometricPlace p) : geometricOrderHom w (.ofMul g) =
      geometricOrderHom w (.ofMul f)-geometricOrderHom w (.ofMul u) := by
    change geometricOrderHom w (.ofMul (f/u)) = _
    rw [ofMul_div,map_sub]
  refine ⟨g,fun w hw => ?_,fun n pos away => ?_⟩
  · change (p : ℤ) ∣ geometricOrderHom w (.ofMul g)
    rw [ordf,show geometricOrderHom w (.ofMul u) = 0 from unit w hw,sub_zero]
    exact div w hw
  · let r := representative p n
    have hp := (Fact.out : p.Prime)
    have odd := hp.odd_of_ne_two (by omega)
    have bounds := Finset.mem_Icc.mp (show r ∈ Finset.Icc 1 ((p-1)/2) from (representative_spec odd away).1)
    have cop : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bounds.1 (by omega))).symm
    have self : representative p r = r := by
      unfold representative
      rw [Nat.mod_eq_of_lt (by omega : r<p),min_eq_left (by omega)]
    obtain ⟨v,hv⟩ := prime_residue_pattern_odd large (by omega : 2<p) f div
    have same : P (.ofMul f) n = P (.ofMul f) r := by
      rw [hv n pos (hp.coprime_iff_not_dvd.mpr away).symm,hv r bounds.1 cop,self]
    change P (.ofMul (f/u)) n = _
    rw [ofMul_div,map_sub,Pi.sub_apply,pat n pos,if_neg away,same]
    change P (.ofMul f) r - (P (.ofMul f) r - _) = _
    exact sub_sub_cancel _ _

end OggCES.J1.Yang

