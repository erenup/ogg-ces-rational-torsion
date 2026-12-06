import OggCES.CompactClassScalarInjection

/-! # Kummer radicands with the same divisor class on the compact modular curve -/

noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry NormalizedCharts GlobalTate
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

local notation "K" => field k N hn
local notation "C" => model k N hn
local instance : Algebra k K := (field k N hn).toSubalgebra.algebra

/-- On the actual compact curve, two radicands with n-divisible divisors
define the same divisor class after division by n precisely when they
differ by a base constant and an nth power of a meromorphic function. -/
theorem divided_divisor_class_eq_iff (n : ℕ) (nn : n ≠ 0) (u v : Kˣ) (d e : Weil C)
    (ud : fourierPrincipal k N hn (Additive.ofMul u) = n • d)
    (ve : fourierPrincipal k N hn (Additive.ofMul v) = n • e) :
    (QuotientAddGroup.mk' (principal k N hn).range) d = (QuotientAddGroup.mk' (principal k N hn).range) e ↔
      ∃ (c : kˣ) (h : Kˣ), u = Units.map (algebraMap k K).toMonoidHom c * (v * h^n) := by
  let φ := fourierPrincipal k N hn
  let q := QuotientAddGroup.mk' (principal k N hn).range
  constructor
  · intro he
    have mem : d-e ∈ (principal k N hn).range := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q (d-e) = 0
      rw [map_sub, show q d = q e from he, sub_self]
    rw [← CompactChart.fourierRange N hn k] at mem
    obtain ⟨a,ha⟩ := mem
    let h := a.toMul
    let r := u / (v*h^n)
    have zero : φ (Additive.ofMul r) = 0 := by
      change φ (Additive.ofMul u - (Additive.ofMul v + n • a)) = 0
      rw [map_sub, map_add, map_nsmul, show φ (Additive.ofMul u) = n • d from ud,
        show φ (Additive.ofMul v) = n • e from ve, show φ a = d-e from ha, nsmul_sub]
      abel
    obtain ⟨b,hb⟩ := (fourierPrincipal_kernel k N hn r).mp zero
    have nz : b ≠ 0 := fun h0 ↦ r.ne_zero (hb.trans (by rw [h0, map_zero]))
    let c := Units.mk0 b nz
    have eqn : r = Units.map (algebraMap k K).toMonoidHom c := Units.ext hb
    exact ⟨c,h,div_eq_iff_eq_mul.mp eqn⟩
  · rintro ⟨c,h,eqn⟩
    let a := Additive.ofMul h
    let b := Units.map (algebraMap k K).toMonoidHom c
    have const : φ (Additive.ofMul b) = 0 :=
      (fourierPrincipal_kernel k N hn b).mpr ⟨c.val,rfl⟩
    have mult : n • d = n • (e + φ a) := by
      calc
        _ = φ (Additive.ofMul u) := ud.symm
        _ = φ (Additive.ofMul b + (Additive.ofMul v + n • a)) := congrArg (fun t ↦ φ (Additive.ofMul t)) eqn
        _ = _ := by rw [map_add, map_add, map_nsmul, const, zero_add,
          show φ (Additive.ofMul v) = n • e from ve, nsmul_add]
    have he : d = e + φ a := nsmul_right_injective nn mult
    have trivial : q (φ a) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      rw [← CompactChart.fourierRange N hn k]
      exact ⟨a,rfl⟩
    change q d = q e
    rw [he, map_add, trivial, add_zero]

/-- For rational radicands, comparing the divided divisors over the
algebraic closure already gives a rational constant and a rational root
factor. Hence the scalar in the generic Kummer comparison descends. -/
theorem rational_twist_of_geometric_divided_divisors (N : ℕ) (hn : N ≠ 0) (n : ℕ) (nn : n ≠ 0)
    (u v : (field ℚ N hn)ˣ) (d e : Weil (model ℚ N hn))
    (ud : fourierPrincipal ℚ N hn (Additive.ofMul u) = n • d)
    (ve : fourierPrincipal ℚ N hn (Additive.ofMul v) = n • e)
    (same : CompactChart.classPullback N hn (QuotientAddGroup.mk' (principal ℚ N hn).range d) =
      CompactChart.classPullback N hn (QuotientAddGroup.mk' (principal ℚ N hn).range e)) :
    ∃ (c : ℚˣ) (h : (field ℚ N hn)ˣ), u = Units.map (algebraMap ℚ (field ℚ N hn)).toMonoidHom c * (v*h^n) :=
  by
    obtain ⟨c,h,eqn⟩ := (divided_divisor_class_eq_iff ℚ N hn n nn u v d e ud ve).mp
      (CompactChart.classPullback_injective N hn same)
    refine ⟨c,h,eqn.trans ?_⟩
    apply congrArg (· * (v*h^n))
    apply Units.ext
    exact congrArg (fun φ : ℚ →+* (field ℚ N hn) ↦ φ c.val) (Subsingleton.elim _ _)

end OggCES.J0.CompactWeil

