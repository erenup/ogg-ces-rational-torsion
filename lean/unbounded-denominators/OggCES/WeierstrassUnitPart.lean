module

public import OggCES.EulerRoot
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Polynomial.Expand

/-! # The normalized unit part on the fraction field of integral p-adic series

Remove the common power of p before applying Weierstrass preparation.
The resulting normalized unit is independent of both the preparation and
the numerator and denominator. Substitution X ↦ Xʳ preserves it.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0.Weierstrass

open PowerSeries
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]

abbrev Series (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]
abbrev Frac (p : ℕ) [Fact p.Prime] := FractionRing (Series p)

/-- One preparation of a nonzero series after separating its p-adic content. -/
structure Preparation (f : Series p) where
  content : ℕ
  poly : Polynomial ℤ_[p]
  unit : (Series p)ˣ
  distinguished : poly.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])
  equation : f = C ((p : ℤ_[p])^content) * ((poly : Series p) * unit)

theorem exists_primitive (f : Series p) (hf : f ≠ 0) :
    ∃ (k : ℕ) (g : Series p), f = C ((p : ℤ_[p])^k) * g ∧
      g.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  classical
  have someCoeff : ∃ n, coeff n f ≠ 0 := by
    by_contra! h
    exact hf (PowerSeries.ext (fun n ↦ by simp [h]))
  let P (k : ℕ) := ∃ n, coeff n f ≠ 0 ∧ (coeff n f).valuation = k
  have existsP : ∃ k, P k := by
    obtain ⟨n, hn⟩ := someCoeff
    exact ⟨_, n, hn, rfl⟩
  let k := Nat.find existsP
  obtain ⟨i, hi, hk⟩ := Nat.find_spec existsP
  have dvd (n : ℕ) : (p : ℤ_[p])^k ∣ coeff n f := by
    by_cases h : coeff n f = 0
    · simp [h]
    · exact Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation _ h _).2
        (Nat.find_min' existsP ⟨n, h, rfl⟩))
  choose a ha using dvd
  refine ⟨k, mk a, PowerSeries.ext (fun n ↦ by simpa only [coeff_C_mul, coeff_mk] using ha n), ?_⟩
  change _ = k at hk
  have hpi : (p : ℤ_[p])^k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hai : a i = ((coeff i f).unitCoeff hi : ℤ_[p]) := by
    apply mul_left_cancel₀ hpi
    rw [← ha, mul_comm, ← hk]
    exact PadicInt.unitCoeff_spec hi
  intro hz
  have h := congrArg (coeff i) hz
  simp only [coeff_map, coeff_mk, map_zero] at h
  rw [hai] at h
  exact (Units.ne_zero (Units.map (IsLocalRing.residue ℤ_[p]).toMonoidHom
    ((coeff i f).unitCoeff hi))) h

def prepare (f : Series p) (hf : f ≠ 0) : Preparation f := by
  classical
  let k := (exists_primitive f hf).choose
  let g := (exists_primitive f hf).choose_spec.choose
  have hg := (exists_primitive f hf).choose_spec.choose_spec
  have hw := isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg.2
  exact ⟨k,_,hw.isUnit.unit,hw.isDistinguishedAt,hg.1.trans (congrArg (_ * ·) hw.eq_mul)⟩

private theorem primitive (P : Polynomial ℤ_[p]) (u : (Series p)ˣ)
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    ((P : Series p) * u).map (IsLocalRing.residue ℤ_[p]) ≠ 0 :=
  (show ((P : Series p) * u).IsWeierstrassFactorization P (u : Series p)
    from ⟨hP,u.isUnit,rfl⟩).map_ne_zero

private theorem content_le {k m : ℕ} {g h : Series p}
    (hg : g.map (IsLocalRing.residue ℤ_[p]) ≠ 0)
    (he : C ((p : ℤ_[p])^k)*g = C ((p : ℤ_[p])^m)*h) : m ≤ k := by
  by_contra! lt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ m by omega)
  have hpow : (p : ℤ_[p])^m = (p : ℤ_[p])^k * ((p : ℤ_[p]) * (p : ℤ_[p])^d) := by
    rw [hd, pow_add, pow_succ, mul_assoc]
  rw [hpow, map_mul, mul_assoc] at he
  have nz : C ((p : ℤ_[p])^k) ≠ 0 := (map_ne_zero_iff _ PowerSeries.C_injective).2
    (pow_ne_zero _ (NeZero.ne _))
  have eqn := mul_left_cancel₀ nz he
  apply hg
  have hz : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span (by simp))
  rw [eqn, map_mul, PowerSeries.map_C, map_mul, hz, zero_mul, map_zero, zero_mul]

theorem Preparation.unit_unique {f : Series p} (a b : Preparation f) : a.unit = b.unit := by
  have eqn := a.equation.symm.trans b.equation
  have hk : a.content = b.content := Nat.le_antisymm
    (content_le (primitive _ _ b.distinguished) eqn.symm)
    (content_le (primitive _ _ a.distinguished) eqn)
  rw [hk] at eqn
  have nz : C ((p : ℤ_[p])^b.content) ≠ 0 := (map_ne_zero_iff _ PowerSeries.C_injective).2
    (pow_ne_zero _ (NeZero.ne _))
  have h := mul_left_cancel₀ nz eqn
  apply Units.ext
  exact (IsWeierstrassFactorization.elim
    (show ((a.poly : Series p) * a.unit).IsWeierstrassFactorization a.poly (a.unit : Series p)
      from ⟨a.distinguished, a.unit.isUnit, rfl⟩)
    ⟨b.distinguished, b.unit.isUnit, h⟩).2

def Preparation.mul {f g : Series p} (a : Preparation f) (b : Preparation g) : Preparation (f*g) where
  content := a.content + b.content
  poly := a.poly*b.poly
  unit := a.unit*b.unit
  distinguished := a.distinguished.mul b.distinguished
  equation := by
    apply (congrArg₂ (· * ·) a.equation b.equation).trans
    rw [pow_add, map_mul, Polynomial.coe_mul, Units.val_mul]
    ring

/-- Dividing a series unit by its constant coefficient is multiplicative. -/
def normalize : (Series p)ˣ →* (Series p)ˣ :=
  MonoidHom.id _ / (Units.map (C : ℤ_[p] →+* Series p).toMonoidHom).comp
    (Units.map PowerSeries.constantCoeff.toMonoidHom)

@[simp] theorem constant_normalize (u : (Series p)ˣ) :
    constantCoeff ((normalize u : (Series p)ˣ) : Series p) = 1 := by
  change constantCoeff ((u : Series p) * C (((Units.map constantCoeff.toMonoidHom u)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = 1
  simp only [map_mul, constantCoeff_C]
  exact (Units.map constantCoeff.toMonoidHom u).val_inv

def preparedUnit (f : Series p) (hf : f ≠ 0) := normalize (prepare f hf).unit

private theorem preparedUnit_mul (f g : Series p) (hf : f ≠ 0) (hg : g ≠ 0) :
    preparedUnit (f*g) (mul_ne_zero hf hg) = preparedUnit f hf * preparedUnit g hg := by
  rw [preparedUnit, (prepare _ _).unit_unique ((prepare f hf).mul (prepare g hg))]
  exact map_mul normalize _ _

def num (z : (Frac p)ˣ) : Series p := (IsFractionRing.div_surjective (Series p) z.val).choose
def den (z : (Frac p)ˣ) : Series p := (IsFractionRing.div_surjective (Series p) z.val).choose_spec.choose
theorem den_ne (z : (Frac p)ˣ) : den z ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.div_surjective (Series p) z.val).choose_spec.choose_spec.1
private theorem ratio (z : (Frac p)ˣ) : algebraMap _ (Frac p) (num z) / algebraMap _ (Frac p) (den z) = z.val :=
  (IsFractionRing.div_surjective (Series p) z.val).choose_spec.choose_spec.2
theorem num_ne (z : (Frac p)ˣ) : num z ≠ 0 := by
  intro hz
  exact z.ne_zero (by rw [← ratio z, hz, map_zero, zero_div])

def fracUnit (z : (Frac p)ˣ) := preparedUnit (num z) (num_ne z) / preparedUnit (den z) (den_ne z)

private theorem fracUnit_eq {a b : Series p} (ha : a ≠ 0) (hb : b ≠ 0) (z : (Frac p)ˣ)
    (hz : algebraMap _ (Frac p) a / algebraMap _ (Frac p) b = z.val) :
    fracUnit z = preparedUnit a ha / preparedUnit b hb := by
  have inj := IsFractionRing.injective (Series p) (Frac p)
  have cross := (div_eq_div_iff (inj.ne (den_ne z) |>.trans_eq (map_zero _))
    (inj.ne hb |>.trans_eq (map_zero _))).mp ((ratio z).trans hz.symm)
  rw [← map_mul, ← map_mul] at cross
  have h := inj cross
  have eqn : preparedUnit (num z*b) (mul_ne_zero (num_ne z) hb) =
      preparedUnit (a*den z) (mul_ne_zero ha (den_ne z)) := by congr 1
  apply div_eq_div_iff_mul_eq_mul.mpr
  rw [preparedUnit_mul _ _ (num_ne z) hb, preparedUnit_mul _ _ ha (den_ne z)] at eqn
  exact eqn

def unitPart : (Frac p)ˣ →* (Series p)ˣ where
  toFun := fracUnit
  map_mul' a b := by
    rw [fracUnit_eq (mul_ne_zero (num_ne a) (num_ne b)) (mul_ne_zero (den_ne a) (den_ne b)) (a*b)
      (by simpa [map_mul, mul_div_mul_comm] using congrArg₂ (· * ·) (ratio a) (ratio b))]
    rw [preparedUnit_mul, preparedUnit_mul, fracUnit, fracUnit, mul_div_mul_comm]
  map_one' := by
    have h := fracUnit_eq (one_ne_zero : (1 : Series p) ≠ 0) one_ne_zero (1 : (Frac p)ˣ) (by simp)
    simpa using h

@[simp] theorem constant_unitPart (f : (Frac p)ˣ) :
    PowerSeries.constantCoeff ((unitPart f : (Series p)ˣ) : Series p) = 1 := by
  have one (x : Series p) (hx : x ≠ 0) :
      Units.map constantCoeff.toMonoidHom (preparedUnit x hx) = 1 := Units.ext (constant_normalize _)
  change ((Units.map constantCoeff.toMonoidHom (preparedUnit (num f) (num_ne f) /
    preparedUnit (den f) (den_ne f))) : ℤ_[p]) = 1
  rw [map_div, one, one, div_self', Units.val_one]

/-- The normalized unit part on an arbitrary numerator/denominator presentation. -/
theorem unitPart_ratio {a b : Series p} (ha : a ≠ 0) (hb : b ≠ 0) (z : (Frac p)ˣ)
    (hz : algebraMap _ (Frac p) a / algebraMap _ (Frac p) b = z.val) :
    unitPart z = preparedUnit a ha / preparedUnit b hb := fracUnit_eq ha hb z hz

private theorem one_distinguished :
    (1 : Polynomial ℤ_[p]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨⟨fun {i} h ↦ by simp at h⟩, Polynomial.monic_one⟩

private def ofUnit (u : (Series p)ˣ) : Preparation u.val :=
  ⟨0, 1, u, one_distinguished, by simp⟩

theorem preparedUnit_of_unit (u : (Series p)ˣ) : preparedUnit u.val u.ne_zero = normalize u :=
  congrArg normalize ((prepare _ _).unit_unique (ofUnit u))

@[simp] theorem unitPart_of_unit (u : (Series p)ˣ) :
    unitPart (Units.map (algebraMap (Series p) (Frac p)).toMonoidHom u) = normalize u := by
  rw [unitPart_ratio u.ne_zero (one_ne_zero : (1 : Series p) ≠ 0) _ (by simp),
    preparedUnit_of_unit u]
  have h1 : preparedUnit (1 : Series p) one_ne_zero = 1 :=
    (preparedUnit_of_unit (1 : (Series p)ˣ)).trans (map_one normalize)
  rw [h1, div_one]

theorem inj_expand {R : Type*} [CommRing R] (r : ℕ) (hr : r ≠ 0) :
    Function.Injective (PowerSeries.expand (R := R) r hr) := by
  intro a b h
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (r*n)) h

theorem distinguished_expand (P : Polynomial ℤ_[p])
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (r : ℕ) (hr : r ≠ 0) :
    (Polynomial.expand ℤ_[p] r P).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, (Polynomial.monic_expand_iff hr.bot_lt).mpr hP.monic⟩
  rw [Polynomial.natDegree_expand] at hi
  rw [Polynomial.coeff_expand hr.bot_lt]
  split_ifs with hd
  · exact hP.mem ((Nat.div_lt_iff_lt_mul hr.bot_lt).2 hi)
  · exact Ideal.zero_mem _

theorem expand_polynomial (P : Polynomial ℤ_[p]) (r : ℕ) (hr : r ≠ 0) :
    PowerSeries.expand r hr (P : Series p) = (Polynomial.expand ℤ_[p] r P : Polynomial ℤ_[p]) := by
  ext i
  simp only [coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_expand hr.bot_lt]

abbrev expandUnit (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) : (Series p)ˣ →* (Series p)ˣ :=
  Units.map (PowerSeries.expand r hr).toMonoidHom

def Preparation.expand {f : Series p} (a : Preparation f) (r : ℕ) (hr : r ≠ 0) :
    Preparation (PowerSeries.expand r hr f) where
  content := a.content
  poly := Polynomial.expand _ r a.poly
  unit := expandUnit p r hr a.unit
  distinguished := distinguished_expand _ a.distinguished r hr
  equation := by
    apply (congrArg (PowerSeries.expand r hr) a.equation).trans
    simp [expandUnit, expand_polynomial]

private theorem normalize_expand (u : (Series p)ˣ) (r : ℕ) (hr : r ≠ 0) :
    normalize (expandUnit p r hr u) = expandUnit p r hr (normalize u) := by
  let a := (Units.map constantCoeff.toMonoidHom u : ℤ_[p]ˣ)
  have h : Units.map constantCoeff.toMonoidHom (expandUnit p r hr u) = a :=
    Units.ext (constantCoeff_expand r hr u.val)
  change expandUnit p r hr u / Units.map C.toMonoidHom _ =
    expandUnit p r hr (u / Units.map C.toMonoidHom a)
  rw [h, map_div]
  congr 1
  exact Units.ext (expand_C r hr _).symm

private theorem preparedUnit_expand (f : Series p) (hf : f ≠ 0) (r : ℕ) (hr : r ≠ 0)
    (hz : PowerSeries.expand r hr f ≠ 0) :
    preparedUnit _ hz = expandUnit p r hr (preparedUnit f hf) := by
  rw [preparedUnit, (prepare _ hz).unit_unique ((prepare f hf).expand r hr)]
  exact normalize_expand _ _ _

/-- The field embedding induced by substitution X ↦ Xʳ. -/
def expandFrac (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) : Frac p →+* Frac p :=
  IsFractionRing.lift (g := (algebraMap _ (Frac p)).comp (PowerSeries.expand r hr).toRingHom)
    ((IsFractionRing.injective (Series p) (Frac p)).comp (inj_expand r hr))

@[simp] theorem expandFrac_algebraMap (f : Series p) (r : ℕ) (hr : r ≠ 0) :
    expandFrac p r hr (algebraMap _ (Frac p) f) = algebraMap _ (Frac p) (PowerSeries.expand r hr f) :=
  IsFractionRing.lift_algebraMap _ _

/-- Substitution on the full fraction field, including fractions whose
numerator and denominator have arbitrary p-adic contents and zeros. -/
theorem unitPart_expand (z : (Frac p)ˣ) (r : ℕ) (hr : r ≠ 0) :
    unitPart (Units.map (expandFrac p r hr).toMonoidHom z) = expandUnit p r hr (unitPart z) := by
  let A := PowerSeries.expand (R := ℤ_[p]) r hr
  have nz (f : Series p) (hf : f ≠ 0) : A f ≠ 0 := (map_ne_zero_iff A (inj_expand r hr)).mpr hf
  have rat := congrArg (expandFrac p r hr) (ratio z)
  rw [map_div₀, expandFrac_algebraMap, expandFrac_algebraMap] at rat
  rw [unitPart_ratio (nz _ (num_ne z)) (nz _ (den_ne z)) _ rat,
    unitPart_ratio (num_ne z) (den_ne z) z (ratio z),
    preparedUnit_expand _ (num_ne z), preparedUnit_expand _ (den_ne z), map_div]

/-- The manuscript's positive-index pattern, now a homomorphism on
nonzero elements of the full fraction field. -/
def pattern (p : ℕ) [Fact p.Prime] : Additive (Frac p)ˣ →+ (ℕ → ZMod p) where
  toFun x := EulerRoot.pattern p (unitPart x.toMul : Series p)
  map_zero' := by
    change EulerRoot.pattern p ((unitPart (1 : (Frac p)ˣ)).val) = 0
    rw [map_one, Units.val_one]
    exact (EulerRoot.padic_root_iff_pattern_zero p 1 (by simp)).mp ⟨1, by simp⟩
  map_add' a b := by
    change EulerRoot.pattern p (unitPart (a.toMul*b.toMul) : Series p) = _
    rw [map_mul, Units.val_mul]
    exact EulerRoot.pattern_mul p _ _ (constant_unitPart a.toMul) (constant_unitPart b.toMul)

/-- A nonzero integral series as a unit of its fraction field. -/
def seriesUnit (f : Series p) (hf : f ≠ 0) : (Frac p)ˣ :=
  Units.mk0 (algebraMap _ (Frac p) f) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf)

theorem unitPart_seriesUnit (f : Series p) (hf : f ≠ 0) :
    unitPart (seriesUnit f hf) = preparedUnit f hf := by
  have h1 : preparedUnit (1 : Series p) one_ne_zero = 1 :=
    (preparedUnit_of_unit (1 : (Series p)ˣ)).trans (map_one normalize)
  rw [unitPart_ratio hf (one_ne_zero : (1 : Series p) ≠ 0) _ (by simp [seriesUnit]), h1, div_one]

private theorem normalize_constant (a : ℤ_[p]ˣ) :
    normalize (Units.map C.toMonoidHom a) = 1 := by
  change _ / Units.map C.toMonoidHom (Units.map constantCoeff.toMonoidHom (Units.map C.toMonoidHom a)) = 1
  have h : Units.map constantCoeff.toMonoidHom (Units.map C.toMonoidHom a) = a :=
    Units.ext (constantCoeff_C _)
  rw [h]
  exact div_self' _

theorem unitPart_constant (a : ℤ_[p]) (ha : a ≠ 0) :
    unitPart (seriesUnit (C a) ((map_ne_zero_iff _ C_injective).mpr ha)) = 1 := by
  let v := a.unitCoeff ha
  let t : Preparation (C a) := ⟨a.valuation, 1, Units.map C.toMonoidHom v, one_distinguished, by
    simp only [Polynomial.coe_one, one_mul, Units.coe_map]
    change C a = C ((p : ℤ_[p]) ^ a.valuation) * C (v : ℤ_[p])
    rw [← map_mul, mul_comm]
    exact congrArg C (PadicInt.unitCoeff_spec ha)⟩
  rw [unitPart_seriesUnit, preparedUnit, (prepare _ _).unit_unique t]
  exact normalize_constant v

theorem unitPart_distinguished (P : Polynomial ℤ_[p]) (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hn : (P : Series p) ≠ 0) : unitPart (seriesUnit (P : Series p) hn) = 1 := by
  let t : Preparation (P : Series p) := ⟨0, P, 1, hP, by simp⟩
  rw [unitPart_seriesUnit, preparedUnit, (prepare _ hn).unit_unique t]
  exact map_one normalize

def parameter (p : ℕ) [Fact p.Prime] : (Frac p)ˣ := seriesUnit X PowerSeries.X_ne_zero

@[simp] theorem unitPart_parameter : unitPart (parameter p) = 1 := by
  let t : Preparation (X : Series p) := {
    content := 0
    poly := Polynomial.X
    unit := 1
    distinguished := ⟨⟨fun {i} h ↦ by
      simp only [Polynomial.natDegree_X, Nat.lt_one_iff] at h
      simp [h]⟩, Polynomial.monic_X⟩
    equation := by simp }
  rw [parameter, unitPart_seriesUnit, preparedUnit, (prepare _ _).unit_unique t]
  exact map_one normalize

theorem normalize_of_constant_one (u : (Series p)ˣ) (hu : constantCoeff u.val = 1) : normalize u = u := by
  have h : Units.map constantCoeff.toMonoidHom u = 1 := Units.ext hu
  change u / Units.map C.toMonoidHom (Units.map constantCoeff.toMonoidHom u) = u
  rw [h, map_one, div_one]

/-- For the Laurent expansion Xᵇu with u(0)=1, the unit part is u.
Both signs of the order and arbitrary integral normalized units are allowed. -/
theorem unitPart_laurent (b : ℤ) (u : (Series p)ˣ) (h : constantCoeff u.val = 1) :
    unitPart (parameter p ^ b * Units.map (algebraMap _ (Frac p)).toMonoidHom u) = u := by
  rw [map_mul, map_zpow, unitPart_parameter, one_zpow, one_mul, unitPart_of_unit, normalize_of_constant_one u h]

end OggCES.J0.Weierstrass
