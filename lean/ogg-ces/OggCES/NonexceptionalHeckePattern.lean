import OggCES.UpstreamHeckeCompatibility
import OggCES.RationalBoundaryManinDrinfeld
import RationalHecke
import RationalHeckeAtChar

/-! # The Hecke pattern for every pair of primes except (2,2) -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open ModularCurve CompactChart CompactWeil CompactHecke IntegralFourier FourierDivisor LargePrime PadicDisc

variable {N ℓ r : ℕ} [NeZero N] [Fact ℓ.Prime]
local notation "hn" => NeZero.ne N
local notation "positive" => Nat.pos_of_ne_zero hn

private theorem scalar_at_compact_primary (hr : r.Prime) (good : ¬ r ∣ N) (regular : r ≠ 2 ∨ ℓ ≠ 2)
    (x : classGroup ℚ N hn) (k : ℕ) (kill : ℓ^k • x = 0) :
    classOp positive hr.ne_zero x = (r+1) • x := by
  let hℓ : ℓ.Prime := Fact.out
  let a := primaryClass positive hℓ.ne_zero x kill
  let y := (rationalJacobianEquiv N).symm a
  have hy : rationalJacobianEquiv N y = a := (rationalJacobianEquiv N).apply_symm_apply a
  have yh : ℓ^k • y = 0 := (rationalJacobianEquiv N).injective (by
    rw [map_nsmul,hy,map_zero]
    exact Subtype.ext kill)
  let q : Nat.Primes := ⟨r,hr⟩
  have scalar : heckeOperatorBar N q y.val = (r+1) • y.val := by
    by_cases eqn : r = ℓ
    · have odd : 2 < ℓ := by have := hℓ.two_le; omega
      exact heckeOperatorBar_galois_fixed_primary N q hℓ odd good y.val k (congrArg Subtype.val yh) y.property
    · exact heckeOperatorBar_galois_fixed_primary_of_ne N q hℓ good eqn y.val k (congrArg Subtype.val yh) y.property
  have compare := rational_hecke_compatible N q y
  rw [scalar,map_nsmul,hy] at compare
  apply classPullback_injective N hn
  change classPullback N hn (classOp positive hr.ne_zero a.val) = _
  rw [← compare,map_nsmul]
  exact congrArg (fun b : degreeZeroClasses FourierGalois.Constants N hn ↦ (r+1) • b.val)
    ((rationalJacobianEquiv_pull N y).symm.trans (congrArg (degreeZeroPullback N hn) hy))

set_option maxRecDepth 4096 in
/-- At a good prime other than the exceptional pair, the normalized
Fourier exponents of every allowed rational function satisfy the Hecke recurrence. -/
theorem hecke_relation_of_nonexceptional (hr : r.Prime) (good : ¬ r ∣ N) (regular : r ≠ 2 ∨ ℓ ≠ 2)
    (f : Functions N) (allowed : Allowed (openDivisor hn) ℓ f) :
    ∀ n > 0, rationalFourierPattern ℓ N f (n*r) = rationalFourierPattern ℓ N f n := by
  let : Fact r.Prime := ⟨hr⟩
  let T := AffineHecke.onFunctions N r hn hr.ne_zero
  obtain ⟨m,g,coprime,eqn⟩ := divisibility_of_primary positive hr (onDivisors hn hr.ne_zero)
    (principal_correspondence hn hr.ne_zero) (rational_boundary_torsion positive)
    (rational_boundary_hecke positive hr good) (fun d k kill ↦ scalar_at_compact_primary hr good regular (toClass positive d) k kill)
    f allowed
  have nz : (m : ZMod ℓ) ≠ 0 := fun h ↦ (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp coprime
    ((ZMod.natCast_eq_zero_iff m ℓ).mp h)
  have van : RationalLevel.principal positive (m • HeckeAtPrime.theta r T f - ℓ • g) = 0 := by
    rw [map_sub,map_nsmul,map_nsmul,eqn,sub_self]
  have pat := RationalLevel.pattern_of_compact_principal_zero (ℓ:=ℓ) positive _ van
  have acts := GoodFourier.pattern_hecke (p:=ℓ) positive (hr.coprime_iff_not_dvd.mpr good) f
  apply hecke_recurrence r hr.one_lt _ _
  intro n _
  have ev := congrFun pat n
  simp only [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply] at ev
  simp only [nsmul_eq_mul,ZMod.natCast_self,zero_mul,sub_zero] at ev
  have z := (mul_eq_zero.mp ev).resolve_left nz
  rw [HeckeAtPrime.theta_apply,map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,
    sub_eq_zero,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at z
  exact ((congrFun acts n).symm.trans z).trans (add_comm ..)

end OggCES.J0.UpstreamModular
