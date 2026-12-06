import OggCES.GammaOneForgetfulDegree
import OggCES.GammaZeroOpenFactorization
import OggCES.CuspidalRepresentativesAgree

/-! # The trivial diamond component of level-prime rational torsion -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J0.UpstreamModular
variable {p : ℕ} [Fact p.Prime]
local notation "C" => AlgebraicClosure ℚ

private theorem coprime_pred (large : 5 ≤ p) : p.Coprime (p-1) := by
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- At prime level the rational cuspidal group on X₀(p) has order dividing
p−1. The p-primary statement of Theorem A therefore gives triviality. -/
theorem gammaZero_level_primary (large : 5 ≤ p) :
    AddCommGroup.primaryComponent (rationalJZero p) p = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have primary := (open_factorization_iff_primary (N:=p) (Fact.out : p.Prime)).mp
    (open_factorization_away_three (by omega : p ≠ 3) p)
  let Cusp := ModularCurve.Cuspidal.rationalClasses p
  let z : Cusp := ⟨x,(mem_rationalCuspidalPoints_iff_invariant_representative p x).mp (primary hx)⟩
  obtain ⟨a,ha⟩ := hx
  have tors : p^a • z = 0 := Subtype.ext
    ((Cusp.subtype.map_nsmul _ z).trans (ha.trans Cusp.subtype.map_zero.symm))
  have div : Nat.card Cusp ∣ p-1 := by
    rw [show Nat.card Cusp = _ from ModularCurve.Cuspidal.natCard_rationalClasses_of_prime p]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have order := Nat.eq_one_of_dvd_coprimes ((coprime_pred large).pow_left a)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors) ((addOrderOf_dvd_natCard z).trans div)
  exact congrArg (fun v : Cusp ↦ v.val) (AddMonoid.addOrderOf_eq_one_iff.mp order)

private theorem top_primary_zero (large : 5 ≤ p) (z : JH p ⊤)
    (fixed : ∀ σ : GaloisGroup, σ • z=z) {a : ℕ} (kill : p^a • z=0) : z=0 := by
  have anyF (F : IntermediateField ℚ (LaurentSeries ℚ)) (eqn : F = modularFunctionFieldFull p)
      (w : Pic0 C (laurentBaseChange C F))
      (hw : ∀ σ : GaloisGroup, σ • w=w) (hk : p^a • w = 0) : w=0 := by
    subst F
    let r : rationalJZero p := ⟨w,hw⟩
    let f := (rationalJZero p).subtype
    have mem : r ∈ AddCommGroup.primaryComponent (rationalJZero p) p :=
      ⟨a,Subtype.ext ((f.map_nsmul _ r).trans (hk.trans f.map_zero.symm))⟩
    rw [gammaZero_level_primary large] at mem
    exact congrArg Subtype.val (show r=0 from mem)
  exact anyF (xHFunctionField p ⊤) ((xHFunctionFieldC_top ℚ p).trans
    (qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull p)) z fixed kill

private theorem diamond_trace_factor (S : Finset ℕ) (good : ∀ d ∈ S, d.Coprime p)
    (cover : ∀ h : (ZMod p)ˣ, h ∈ (⊤ : Subgroup (ZMod p)ˣ) →
      ∃! d : ℕ, d ∈ S ∧ (d : ZMod p) = (h : ZMod p)) :
    ∃ (pull : JH p ⊤ →+ JOne p) (push : JOne p →+ JH p ⊤) (m : ℕ),
      (∀ (σ : GaloisGroup) (z : JOne p), push (σ • z) = σ • push z) ∧
      ∀ z : JOne p, ∑ d ∈ S, diamondOneBar p d z = m • pull (push z) := by
  let : HasPrincipalDivisors C ↥(x1FunctionFieldBar p) :=
    (isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C p).toHasPrincipalDivisors
  let inclusion := xHFunctionFieldC_le_x1 ℚ p ⊤
  obtain ⟨pull,push,c,m,h⟩ :=
    JH.exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq p ⊤
      (heckeDiamondInputsAll p) (inclusionBar C inclusion) (coe_inclusionBar C inclusion)
      S good (fun _ _ ↦ trivial) cover
  exact ⟨pull,push,m,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩

/-- For every prime p ≥ 5 the rational p-primary torsion on J₁(p) has
zero diamond trace. This covers all p-power orders. -/
theorem level_primary_diamond_trace_zero (large : 5 ≤ p) (x : rationalJOne p)
    (hx : x ∈ AddCommGroup.primaryComponent (rationalJOne p) p) :
    ∑ d ∈ Finset.Ico 1 p, diamondOneBar p d x.val = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let S := Finset.Ico 1 p
  have good (d : ℕ) (hd : d ∈ S) : d.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd).2)).symm
  have cover (h : (ZMod p)ˣ) (_ : h ∈ (⊤ : Subgroup (ZMod p)ˣ)) :
      ∃! d : ℕ, d ∈ S ∧ (d : ZMod p) = (h : ZMod p) := by
    refine ⟨(h:ZMod p).val,⟨Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr (Units.ne_zero h),ZMod.val_lt _⟩,
      ZMod.natCast_zmod_val _⟩,?_⟩
    rintro d ⟨hd,eqn⟩
    exact (ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hd).2).symm.trans (congrArg ZMod.val eqn)
  obtain ⟨pull,push,m,equiv,trace⟩ := diamond_trace_factor S good cover
  obtain ⟨k,hk⟩ := hx
  let f := (rationalJOne p).subtype
  have killed : p^k • x.val = 0 := (f.map_nsmul _ x).symm.trans ((congrArg f hk).trans f.map_zero)
  have vanishes : push x.val = 0 := top_primary_zero large _ (fun σ ↦
    (equiv σ x.val).symm.trans (congrArg push (x.property σ)))
    ((push.map_nsmul (p^k) x.val).symm.trans ((congrArg push killed).trans push.map_zero))
  exact (trace x.val).trans (by rw [vanishes,map_zero,smul_zero])

/-- The trivial diamond eigenspace of J₁(p)(ℚ)[p^∞] vanishes, the
i=0 component of the level-prime part in Ohta §3.3. -/
theorem level_primary_eq_zero_of_diamond_fixed (large : 5 ≤ p) (x : rationalJOne p)
    (hx : x ∈ AddCommGroup.primaryComponent (rationalJOne p) p)
    (fixed : ∀ d : ℕ, d.Coprime p → diamondOneBar p d x.val=x.val) : x=0 := by
  obtain ⟨a,ha⟩ := hx
  let f := (rationalJOne p).subtype
  have killed : p^a • x.val = 0 := (f.map_nsmul _ x).symm.trans ((congrArg f ha).trans f.map_zero)
  have trace := level_primary_diamond_trace_zero large x ⟨a,ha⟩
  have each (d : ℕ) (hd : d ∈ Finset.Ico 1 p) : diamondOneBar p d x.val = x.val :=
    fixed d ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd).2)).symm
  rw [Finset.sum_congr rfl each,Finset.sum_const,Nat.card_Ico] at trace
  exact Subtype.ext (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((coprime_pred large).pow_left a) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr trace)))

end OggCES.J1.Cuspidal

