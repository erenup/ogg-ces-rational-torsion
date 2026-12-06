module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# The divisor argument of §2, "From functions to torsion"

`F` is an abelian group written additively. For functions one takes
`Additive Kˣ`, so addition means multiplication and `n • f` means raising
to the power `n`. The kernel of the divisor map away from the cusps consists
of the modular units, including constants.
-/

@[expose] public section

namespace OggCES

variable {F D Y G : Type*} [AddCommGroup F] [AddCommGroup D]
  [AddCommGroup Y] [AddCommGroup G]

/-- If the divisor of a function is divisible by `n` away from the cusps,
the function is a unit times an `n`-th power. -/
def UnitFactorization (v : F →+ Y) (n : ℕ) : Prop :=
  ∀ f y, v f = n • y → ∃ u h, v u = 0 ∧ f = u + n • h

/-- In the multiplicative group of a function field this is precisely
factorization as a unit times a power. Constants already have zero divisor. -/
theorem unitFactorization_iff_mul {K : Type*} [Field K]
    (v : Additive Kˣ →+ Y) (n : ℕ) :
    UnitFactorization v n ↔
      ∀ (f : Kˣ) (y : Y), v (Additive.ofMul f) = n • y →
        ∃ u h : Kˣ, v (Additive.ofMul u) = 0 ∧ f = u * h ^ n :=
  Iff.rfl

/-- A subgroup contains each element whose `n`-fold multiple it contains. -/
def SaturatedAt (S : AddSubgroup G) (n : ℕ) : Prop :=
  ∀ x : G, n • x ∈ S → x ∈ S

theorem factorization_iff_saturated [HasUniqueDiv Y] (v : F →+ Y)
    {n : ℕ} (hn : n ≠ 0) :
    UnitFactorization v n ↔ SaturatedAt v.range n := by
  constructor
  · rintro fac y ⟨f, hf⟩
    obtain ⟨u, h, hu, rfl⟩ := fac f y hf
    refine ⟨h, nsmul_right_injective hn ?_⟩
    simpa [hu] using hf
  · intro sat f y hf
    obtain ⟨h, hh⟩ := sat y ⟨f, hf⟩
    exact ⟨f - n • h, h, by simp [hf, hh], by simp⟩

theorem SaturatedAt.pow {S : AddSubgroup G} {n : ℕ} (sat : SaturatedAt S n)
    (k : ℕ) : SaturatedAt S (n ^ k) := by
  induction k with
  | zero => simp [SaturatedAt]
  | succ k ih =>
    intro x hx
    rw [pow_succ, mul_smul] at hx
    exact sat x (ih _ hx)

/-- Part (a) of the Kummer lemma, for every exponent, including `k = 0`. -/
theorem factorization_pow [HasUniqueDiv Y] (v : F →+ Y) {n : ℕ} (hn : n ≠ 0)
    (fac : UnitFactorization v n) (k : ℕ) : UnitFactorization v (n ^ k) :=
  (factorization_iff_saturated v (pow_ne_zero k hn)).2
    (((factorization_iff_saturated v hn).1 fac).pow k)

/-- `D` represents rational divisors of degree zero. The quotient by the
principal divisors gives their class group. Restricting a divisor to the
complement of the cusps kills exactly the cuspidal divisors. -/
def cuspidalClasses (principal : F →+ D) (restrict : D →+ Y) :
    AddSubgroup (D ⧸ principal.range) :=
  restrict.ker.map (QuotientAddGroup.mk' principal.range)

/-- Pulling back geometric cuspidal classes along extension of scalars gives the
subgroup of rational classes which are geometrically cuspidal. -/
def geometricallyCuspidal {F' D' Y' : Type*} [AddCommGroup F'] [AddCommGroup D'] [AddCommGroup Y']
    (principal : F →+ D) (principal' : F' →+ D') (restrict' : D' →+ Y') (base : D →+ D')
    (hp : principal.range ≤ principal'.range.comap base) : AddSubgroup (D ⧸ principal.range) :=
  (cuspidalClasses principal' restrict').comap (QuotientAddGroup.map _ _ base hp)

/-- Extension of a rational divisor supported on cusps is still supported on cusps. -/
theorem cuspidalClasses_le_geometricallyCuspidal {F' D' Y' : Type*}
    [AddCommGroup F'] [AddCommGroup D'] [AddCommGroup Y']
    (principal : F →+ D) (restrict : D →+ Y) (principal' : F' →+ D') (restrict' : D' →+ Y')
    (base : D →+ D') (hp : principal.range ≤ principal'.range.comap base)
    (support : restrict.ker ≤ restrict'.ker.comap base) :
    cuspidalClasses principal restrict ≤ geometricallyCuspidal principal principal' restrict' base hp := by
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨base d,support hd,rfl⟩

/-- A divisor has a cuspidal representative iff its restriction is principal
on the complement of the cusps. -/
theorem mk_mem_cuspidalClasses_iff (principal : F →+ D) (restrict : D →+ Y)
    (d : D) : (QuotientAddGroup.mk' principal.range) d ∈ cuspidalClasses principal restrict ↔
      restrict d ∈ (restrict.comp principal).range := by
  constructor
  · rintro ⟨e, he, hclass⟩
    obtain ⟨f, hf⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hclass.symm
    refine ⟨f, ?_⟩
    change restrict (principal f) = restrict d
    have hz : restrict e = 0 := he
    simp [hf, hz]
  · rintro ⟨f, hf⟩
    refine ⟨d - principal f, ?_, ?_⟩
    · change restrict (d - principal f) = 0
      simp [show restrict (principal f) = restrict d from hf]
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact ⟨-f, by simp⟩

/-- Part (c) of the Kummer lemma. -/
theorem cuspidal_saturated_of_factorization [HasUniqueDiv Y]
    (principal : F →+ D) (restrict : D →+ Y) {n : ℕ} (hn : n ≠ 0)
    (fac : UnitFactorization (restrict.comp principal) n) :
    SaturatedAt (cuspidalClasses principal restrict) n := by
  intro x hx
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective principal.range x
  rw [← map_nsmul, mk_mem_cuspidalClasses_iff, map_nsmul] at hx
  exact (mk_mem_cuspidalClasses_iff principal restrict d).2
    (((factorization_iff_saturated _ hn).1 fac) _ hx)

/-- If every divisor on the open curve lifts to a degree-zero divisor on the
compact curve (e.g. by subtracting its degree times a rational cusp), the
saturation criterion is equivalent to the factorization statement. -/
theorem factorization_iff_cuspidal_saturated [HasUniqueDiv Y]
    (principal : F →+ D) (restrict : D →+ Y) (surj : Function.Surjective restrict)
    {n : ℕ} (hn : n ≠ 0) :
    UnitFactorization (restrict.comp principal) n ↔
      SaturatedAt (cuspidalClasses principal restrict) n := by
  refine ⟨cuspidal_saturated_of_factorization principal restrict hn, fun sat ↦ ?_⟩
  apply (factorization_iff_saturated _ hn).2
  intro y hy
  obtain ⟨d, rfl⟩ := surj y
  apply (mk_mem_cuspidalClasses_iff principal restrict d).1
  apply sat
  rwa [← map_nsmul, mk_mem_cuspidalClasses_iff, map_nsmul]

theorem SaturatedAt.primary_le {S : AddSubgroup G} {n : ℕ} (sat : SaturatedAt S n) :
    AddCommGroup.primaryComponent G n ≤ S := by
  rintro x ⟨k, hk⟩
  exact sat.pow k x (hk ▸ S.zero_mem)

/-- Part (b) of the Kummer lemma. -/
theorem primary_le_cuspidal_of_factorization [HasUniqueDiv Y]
    (principal : F →+ D) (restrict : D →+ Y) {n : ℕ} (hn : n ≠ 0)
    (fac : UnitFactorization (restrict.comp principal) n) :
    AddCommGroup.primaryComponent (D ⧸ principal.range) n ≤
      cuspidalClasses principal restrict :=
  (cuspidal_saturated_of_factorization principal restrict hn fac).primary_le

end OggCES
