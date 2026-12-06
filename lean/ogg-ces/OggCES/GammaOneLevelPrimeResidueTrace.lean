import OggCES.GammaOneLevelPrimeUnitPatterns
import OggCES.GammaOnePrimeCuspClassification
import OggCES.GammaOneCuspWidthFormula

/-! # The residue sum and the order at zero under all diamond operators -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve ModularGroup OggCES.J1.HeckeRelation
variable (p : ℕ) [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F
local notation "P" => Fourier.pattern p p
local notation "I" => Subtype (fun i : ℕ => i ∈ indices p)

private theorem sum_signed_units {G : Type*} [AddCommMonoid G] (large : 5 ≤ p)
    (f : (ZMod p)ˣ → G) (even : ∀ a, f (-a) = f a) :
    ∑ a : (ZMod p)ˣ, f a = 2 • ∑ i : I, f (primeLabelUnit p i) := by
  classical
  let signed : I ⊕ I → (ZMod p)ˣ := Sum.elim (primeLabelUnit p) (fun i => -primeLabelUnit p i)
  have hp := (Fact.out : p.Prime)
  have odd := hp.odd_of_ne_two (by omega)
  have onto (a : (ZMod p)ˣ) : ∃ t, signed t = a := by
    have pos := ZMod.val_pos.mpr a.ne_zero
    have lt := ZMod.val_lt a.val
    obtain ⟨hi,cls⟩ := Yang.representative_spec odd
      (Nat.not_dvd_of_pos_of_lt pos lt : ¬ p ∣ a.val.val)
    let i : I := ⟨Yang.representative p a.val.val,hi⟩
    rw [ZMod.natCast_zmod_val] at cls
    rcases cls with c|c
    · exact ⟨Sum.inl i,Units.ext c.symm⟩
    · exact ⟨Sum.inr i,Units.ext c.symm⟩
  have half : Nat.card I = (p-1)/2 := by rw [Nat.card_eq_finsetCard,indices,Nat.card_Icc,Nat.add_sub_cancel]
  have card : Nat.card (I ⊕ I) = Nat.card (ZMod p)ˣ := by
    rw [Nat.card_sum,half,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
    obtain ⟨k,hk⟩ := odd
    omega
  let e := Equiv.ofBijective signed ((Nat.bijective_iff_surjective_and_card signed).mpr ⟨onto,card⟩)
  calc
    _ = ∑ t : I ⊕ I, f (signed t) := (e.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ i : I, f (primeLabelUnit p i)) + (∑ i : I, f (-primeLabelUnit p i)) = _
      simp only [even,two_nsmul]

/-- Twice the signed residue sum equals the full diamond trace of the first
Euler exponent on every open-divisible rational function. -/
theorem diamond_sum_first_eq_twice (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    (∑ a : (ZMod p)ˣ, P (.ofMul (translate p a f)) 1) = 2*(∑ i ∈ indices p, P (.ofMul f) i) := by
  have step (r : ℕ) (pr : r.Prime) (good : r.Coprime p) (u : Fˣ) (du : OpenDivisible p p u) :=
    @prime_hecke_step_odd_characteristic p r p _ ⟨pr⟩ _ large (by omega) good u du
  have e := sum_signed_units p large (fun a => P (.ofMul (translate p a f)) 1) (fun a => by
    unfold HeckeRelation.translate
    rw [Diamond.pullback_neg])
  rw [e,← Finset.sum_coe_sort (s := indices p) (f := fun i => P (.ofMul f) i),two_nsmul,two_mul]
  suffices same : (∑ i : I, P (.ofMul (translate p (primeLabelUnit p i) f)) 1) =
      ∑ i : I, P (.ofMul f) i.val by rw [same]
  apply Finset.sum_congr rfl
  intro i _
  have bounds := Finset.mem_Icc.mp (show i.val ∈ Finset.Icc 1 ((p-1)/2) from i.property)
  have cop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bounds.1 (by omega))).symm
  exact (index_of_prime_steps step i.val bounds.1 cop f div).symm

/-- The unweighted residue sum of any open-divisible function is invariant
under every diamond, also in the residue characteristic of the level. -/
theorem residue_sum_diamond (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) (d : (ZMod p)ˣ) :
    (∑ i ∈ indices p, P (.ofMul (translate p d f)) i) = ∑ i ∈ indices p, P (.ofMul f) i := by
  have two : (2 : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  apply mul_left_cancel₀ two
  rw [← diamond_sum_first_eq_twice p large (translate p d f) (translated_divisible div d),
    ← diamond_sum_first_eq_twice p large f div]
  have mul (a : (ZMod p)ˣ) : translate p a (translate p d f) = translate p (a*d) f :=
    Units.ext (Diamond.pullback_mul p a d f.val).symm
  simp only [mul]
  exact Equiv.sum_comp (Equiv.mulRight d) (fun a => P (.ofMul (translate p a f)) 1)

/-- All diamond translates of zero are in one geometric Galois orbit. In
particular the normalized zero-cusp order of rational functions is diamond invariant. -/
theorem zero_order_diamond (large : 5 ≤ p) (f : Fˣ) (d : (ZMod p)ˣ) :
    (fourierCuspPlace p S).ord (ι (translate p d f).val) = (fourierCuspPlace p S).ord (ι f.val) := by
  let w := fourierCuspPlace p S
  have mult := fourierCusp_poleMultiplicity large S
  change (-w.ord (geometricJ p)).toNat = p/(p.gcd 1) at mult
  rw [Nat.gcd_one_right,Nat.div_one] at mult
  have pole : w.ord (geometricJ p) < 0 := fourierCuspPlace_pole p S
  have width : w.ord (geometricJ p) = -(p : ℤ) := by omega
  have other {v : GeometricPlace p} (hv : v.ord (geometricJ p) = -(p : ℤ)) : ¬ inInfinityOrbit p v := by
    rintro ⟨a,rfl⟩
    rw [Diamond.order_j,infinity_order_j] at hv
    omega
  have same := Diamond.order_j p d w
  obtain ⟨σ,sends⟩ := prime_cusp_complement_transitive p large w (Diamond.pointAction p d • w)
    pole (same.symm ▸ pole) (other width) (other (same.trans width))
  have invariant : arithmeticGalois F σ • ι f.val = ι f.val := (mem_range_rationalFunctionHom_iff _ _).mp ⟨_,rfl⟩ σ
  have e := SemilinearAut.ord_smul (arithmeticGalois F σ) w (ι f.val)
  rw [invariant,sends] at e
  exact (Diamond.order_pullback p d f.val w).trans e

end OggCES.J1.Cuspidal

