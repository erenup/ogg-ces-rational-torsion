import OggCES.J0
import OggCES.GammaZeroCusps
import OggCES.DivisorCriterion
import Mathlib.Data.Nat.Factorization.Basic

/-!
# From reduction and the Hecke correspondence to the pattern relation

This file treats the Γ₀ case of the Hecke lemma at torsion primes ℓ ≥ 5.
The group of rational degree-zero divisors maps surjectively onto the open
divisors: add a multiple of the rational cusp at infinity to correct degree.
The class of a divisor lives in the actual quotient by principal divisors.
-/

section

universe uD uS

namespace OggCES.J0

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]

private theorem gcd_after_coprime_cancellation {m d N : ℕ} (hd : d ∣ m) (hcop : d.Coprime N) :
    (m/d).gcd N = m.gcd N := by
  rw [← hcop.gcd_mul_left_cancel (m/d), Nat.mul_div_cancel' hd]

/-- The Hecke representatives send a primitive column (a,c) to (ra,c)
or (a+jc,rc). After reducing either fraction the gcd of its denominator
with the level is preserved, including the cusp c=0. -/
theorem cusp_level_hecke {N r c : ℕ} (hr : r.Coprime N) (a j : ℤ)
    (primitive : a.natAbs.Coprime c) :
    (c / ((r : ℤ)*a).natAbs.gcd c).gcd N = c.gcd N ∧
    ((r*c) / (a+j*c).natAbs.gcd (r*c)).gcd N = c.gcd N := by
  have h1 : ((r : ℤ)*a).natAbs.gcd c ∣ r := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, primitive.gcd_mul_right_cancel]
    exact Nat.gcd_dvd_left r c
  have hred : (a+j*c).natAbs.Coprime c := by
    change (a + j * c).gcd (c : ℤ) = 1
    rw [Int.gcd_add_mul_right_left]
    exact primitive
  have h2 : (a+j*c).natAbs.gcd (r*c) ∣ r := by
    rw [hred.symm.gcd_mul_right_cancel_right]
    exact Nat.gcd_dvd_right _ _
  exact ⟨gcd_after_coprime_cancellation (Nat.gcd_dvd_right _ _) (hr.of_dvd_left h1),
    (gcd_after_coprime_cancellation (Nat.gcd_dvd_right _ _) (hr.of_dvd_left h2)).trans
      (hr.gcd_mul_left_cancel c)⟩

/-- On a finite transitive Galois orbit, an equivariant correspondence of
degree k multiplies every invariant divisor by k. The input multiplicity
M(a,b) is indexed by source and target. This is the orbit-sum argument
that gives the Γ₀ cusp action when combined with preservation of the level. -/
theorem orbit_hecke_on_invariant {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X] (k : ℤ) (M : X → X → ℤ)
    (equivariant : ∀ (g : G) a b, M (g • a) (g • b) = M a b)
    (degree : ∀ a, ∑ b, M a b = k) (z : X → ℤ)
    (invariant : ∀ (g : G) a, z (g • a) = z a) (x : X) :
    ∑ a, M a x * z a = k * z x := by
  classical
  let row (b : X) := ∑ a, M a b
  have rowConst (b c : X) : row b = row c := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G b c
    calc
      row b = ∑ a, M (g • a) (g • b) := Finset.sum_congr rfl (fun a _ ↦ (equivariant g a b).symm)
      _ = row (g • b) := Equiv.sum_comp (MulAction.toPerm g) (fun a ↦ M a (g • b))
  let : Nonempty X := ⟨x⟩
  have hcard : (Fintype.card X : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hrow : row x = k := by
    apply mul_left_cancel₀ hcard
    calc
      (Fintype.card X : ℤ) * row x = ∑ _ : X, row x := by simp
      _ = ∑ b, row b := Finset.sum_congr rfl (fun b _ ↦ rowConst x b)
      _ = ∑ a, ∑ b, M a b := Finset.sum_comm
      _ = (Fintype.card X : ℤ) * k := by simp [degree]
  calc
    ∑ a, M a x * z a = ∑ a, M a x * z x := by
      apply Finset.sum_congr rfl
      intro a _
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x a
      rw [invariant]
    _ = k * z x := by rw [← Finset.sum_mul, ← hrow]

/-- Inputs at one prime of good reduction, including both operations of the
Hecke correspondence and its special-fiber Eichler–Shimura formula.
Functions are written additively, so `r • f` is the `r`-th power. -/
structure HeckeAtPrime (ℓ r N : ℕ) [Fact ℓ.Prime] [NeZero N] (v : F →+ Y) (pat : F →+ (ℕ → ZMod ℓ)) where
  Div : Type uD
  [addDiv : AddCommGroup Div]
  Special : Type uS
  [addSpecial : AddCommGroup Special]
  principal : F →+ Div
  restrict : Div →+ Y
  restrict_surjective : Function.Surjective restrict
  open_principal : ∀ f, restrict (principal f) = v f
  constant_pattern : ∀ f, principal f = 0 → pat f = 0
  cusps : CuspDivisorComparison N principal restrict
  onFunctions : F →+ F
  onDivisors : Div →+ Div
  principal_hecke : ∀ f, principal (onFunctions f) = onDivisors (principal f)
  cuspCorrespondence : cusps.HeckeCorrespondence r onDivisors
  reduction : (Div ⧸ principal.range) →+ Special
  frobenius : Special →+ Special
  verschiebung : Special →+ Special
  frobenius_rational : ∀ P, frobenius (reduction P) = reduction P
  verschiebung_frobenius : ∀ s, verschiebung (frobenius s) = r • s
  eichlerShimura : ∀ d,
    reduction (QuotientAddGroup.mk' principal.range (onDivisors d)) =
      frobenius (reduction (QuotientAddGroup.mk' principal.range d)) +
      verschiebung (reduction (QuotientAddGroup.mk' principal.range d))
  reduction_injective : ∀ P, IsOfFinAddOrder P → (Odd r ∨ r.Coprime (addOrderOf P)) →
    reduction P = 0 → P = 0
  pattern_hecke : ∀ f, (∃ y, v f = ℓ • y) → ∀ n > 0,
    pat (onFunctions f) n = patternU r (pat f) n + patternB r (pat f) n

attribute [instance] HeckeAtPrime.addDiv HeckeAtPrime.addSpecial

namespace HeckeAtPrime

variable {ℓ r N : ℕ} [hp : Fact ℓ.Prime] [NeZero N] {v : F →+ Y} {pat : F →+ (ℕ → ZMod ℓ)}

/-- The Hecke difference Θ=T−(r+1), written at any one of the three levels
(functions, divisors and classes). -/
def theta {A : Type*} [AddCommGroup A] (r : ℕ) (T : A →+ A) : A →+ A :=
  T - (r+1) • AddMonoidHom.id A

@[simp] theorem theta_apply {A : Type*} [AddCommGroup A] (r : ℕ) (T : A →+ A) (a : A) :
    theta r T a = T a - (r+1) • a := rfl

/-- The divisor presentation respects the Hecke difference. -/
theorem principal_theta (s : HeckeAtPrime ℓ r N v pat) (f : F) :
    s.principal (theta r s.onFunctions f) = theta r s.onDivisors (s.principal f) := by
  simp [s.principal_hecke]

/-- The difference Θ on classes comes from Θ on divisors, which preserves
principal divisors by the norm formula for the correspondence. -/
def classTheta (s : HeckeAtPrime ℓ r N v pat) :
    (s.Div ⧸ s.principal.range) →+ (s.Div ⧸ s.principal.range) :=
  QuotientAddGroup.map _ _ (theta r s.onDivisors) (by
    rintro _ ⟨f, rfl⟩
    exact ⟨theta r s.onFunctions f, s.principal_theta f⟩)

@[simp] theorem classTheta_mk (s : HeckeAtPrime ℓ r N v pat) (d : s.Div) :
    s.classTheta (QuotientAddGroup.mk' s.principal.range d) =
      QuotientAddGroup.mk' s.principal.range (theta r s.onDivisors d) := rfl

/-- Frobenius acts trivially on reduced rational points. The Eichler–Shimura
formula and V∘Fr=[r] thus give zero after reducing ΘP, for every P. -/
theorem reduce_classTheta (s : HeckeAtPrime ℓ r N v pat) (P : s.Div ⧸ s.principal.range) :
    s.reduction (s.classTheta P) = 0 := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective s.principal.range P
  let p := s.reduction (QuotientAddGroup.mk' s.principal.range d)
  have hv : s.verschiebung p = r • p := by
    simpa only [p, s.frobenius_rational] using s.verschiebung_frobenius p
  simp only [classTheta_mk, theta_apply, map_sub, map_nsmul, s.eichlerShimura,
    s.frobenius_rational]
  change p + s.verschiebung p - (r+1) • p = 0
  rw [hv, add_nsmul, one_nsmul, add_comm, sub_self]

/-- Applying Θ to a primary point gives a primary point with zero reduction.
For r≠ℓ its order is prime to r. For r=ℓ≥5 the odd-prime injectivity
statement applies to all torsion. -/
theorem classTheta_primary (s : HeckeAtPrime ℓ r N v pat) (hℓ : 5 ≤ ℓ) (hr : r.Prime)
    (P : s.Div ⧸ s.principal.range) (k : ℕ) (hk : ℓ^k • P = 0) : s.classTheta P = 0 := by
  have hQ : ℓ^k • s.classTheta P = 0 := by rw [← map_nsmul, hk, map_zero]
  have hfin : IsOfFinAddOrder (s.classTheta P) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, pow_pos hp.out.pos k, hQ⟩
  apply s.reduction_injective _ hfin _ (s.reduce_classTheta _)
  by_cases h : r = ℓ
  · exact Or.inl (hr.odd_of_ne_two (by omega))
  · exact Or.inr (((Nat.coprime_primes hr hp.out).2 h).pow_right k |>.of_dvd_right
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ))

/-- The open divisor divided by ℓ has a lift d of degree zero. Its class
is torsion by Manin–Drinfeld, because ℓ[d] is cuspidal. For m the
prime-to-ℓ part of its order, mΘd is principal. -/
theorem cleared_principal (s : HeckeAtPrime ℓ r N v pat) (hℓ : 5 ≤ ℓ) (hr : r.Prime)
    (f : F) (d : s.Div) (hd : v f = ℓ • s.restrict d) :
    ∃ (m : ℕ) (g : F), ℓ.Coprime m ∧ m • theta r s.onDivisors d = s.principal g ∧
      s.principal (theta r s.onFunctions f) = ℓ • theta r s.onDivisors d := by
  let q := QuotientAddGroup.mk' s.principal.range
  let P := q d
  let e := ℓ • d - s.principal f
  have he : s.restrict e = 0 := by simp [e, s.open_principal, hd]
  have hp0 : q (s.principal f) = 0 :=
    (QuotientAddGroup.eq_zero_iff (s.principal f)).2 ⟨f, rfl⟩
  have hclass : q e = ℓ • P := by simp [e, P, hp0]
  have ht : IsOfFinAddOrder (ℓ • P) := hclass ▸ s.cusps.maninDrinfeld e he
  obtain ⟨a, ha, hkill⟩ := ht.exists_nsmul_eq_zero
  have hP : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨a * ℓ, mul_pos ha hp.out.pos, by simpa [mul_smul] using hkill⟩
  let o := addOrderOf P
  let m := ordCompl[ℓ] o
  have hm : ℓ.Coprime m := Nat.coprime_ordCompl hp.out (addOrderOf_pos_iff.mpr hP).ne'
  have hprimary : ℓ ^ o.factorization ℓ • (m • P) = 0 := by
    rw [← mul_smul, show ℓ ^ o.factorization ℓ * m = o from Nat.ordProj_mul_ordCompl_eq_self o ℓ]
    exact addOrderOf_nsmul_eq_zero P
  have hTheta := s.classTheta_primary hℓ hr (m • P) _ hprimary
  have hprincipal : m • theta r s.onDivisors d ∈ s.principal.range := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    change q (m • theta r s.onDivisors d) = 0
    simpa only [P, q, map_nsmul, classTheta_mk] using hTheta
  obtain ⟨g, hg⟩ := hprincipal
  refine ⟨m, g, hm, hg.symm, ?_⟩
  have heTheta : theta r s.onDivisors e = 0 := by rw [theta_apply, s.cuspCorrespondence.cusp_hecke e he, sub_self]
  rw [show e = ℓ • d - s.principal f from rfl, map_sub, map_nsmul, sub_eq_zero] at heTheta
  exact (s.principal_theta f).trans heTheta.symm

/-- The coefficient equation required for the large-prime induction.
The passage from mΘf to Θf uses the inverse of m in Fℓ. -/
theorem coefficient_eq (s : HeckeAtPrime ℓ r N v pat) (hℓ : 5 ≤ ℓ) (hr : r.Prime) (f : F)
    (hf : ∃ y, v f = ℓ • y) (n : ℕ) (hn : 0 < n) :
    patternU r (pat f) n + patternB r (pat f) n = pat f n + (r : ZMod ℓ) * pat f n := by
  obtain ⟨y, hy⟩ := hf
  obtain ⟨d, hd⟩ := s.restrict_surjective y
  obtain ⟨m, g, hcop, hg, hΘ⟩ := s.cleared_principal hℓ hr f d (hd ▸ hy)
  have hconst : s.principal (m • theta r s.onFunctions f - ℓ • g) = 0 := by
    rw [map_sub, map_nsmul, hΘ, smul_comm m ℓ, hg, map_nsmul, sub_self]
  have hmn : (m : ZMod ℓ) ≠ 0 := by
    intro hm
    exact hp.out.coprime_iff_not_dvd.mp hcop ((ZMod.natCast_eq_zero_iff m ℓ).1 hm)
  have hpat := congrFun (s.constant_pattern _ hconst) n
  simp only [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hpat
  simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, sub_zero] at hpat
  have hz : pat (theta r s.onFunctions f) n = 0 := (mul_eq_zero.mp hpat).resolve_left hmn
  rw [theta_apply, map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul,
    sub_eq_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hz
  rw [← s.pattern_hecke f ⟨y, hy⟩ n hn, hz, add_comm]

end HeckeAtPrime
end OggCES.J0
