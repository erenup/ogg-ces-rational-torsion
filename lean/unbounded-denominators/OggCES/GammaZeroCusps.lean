module

public import OggCES.CuspDegree
public import OggCES.LevelComparison
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.Data.ZMod.Units

/-! # The Γ₀(N)-orbit of a rational cusp

Use a matrix carrying ∞ to the cusp. Two matrices give the same cusp orbit
precisely when an explicit integral linear congruence in a translation
parameter is solvable. -/

@[expose] public section

noncomputable section

namespace OggCES.J0

open Matrix SpecialLinearGroup CongruenceSubgroup OnePoint ModularGroup
open scoped MatrixGroups

/-- Actual cusp orbits for the real Möbius action of Γ₀(N). -/
abbrev GammaZeroCusps (N : ℕ) := CuspOrbits (Gamma0 N : Subgroup (GL (Fin 2) ℝ))

variable {N : ℕ} [NeZero N]

theorem isGammaCusp (g : SL(2,ℤ)) :
    IsCusp (mapGL ℝ g • ∞) (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
  exact ⟨g,rfl⟩

/-- Map an integral matrix to its cusp on Γ₀(N). -/
def gammaZeroCusp (N : ℕ) [NeZero N] (g : SL(2,ℤ)) : GammaZeroCusps N :=
  ⟦(⟨mapGL ℝ g • ∞, isGammaCusp g⟩ : cuspsSubMulAction (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))⟧

theorem gammaZeroCusp_surjective : Function.Surjective (gammaZeroCusp N) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ y =>
    obtain ⟨g,hg⟩ := isCusp_SL2Z_iff'.mp
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp y.property)
    exact ⟨g, congrArg (Quotient.mk _) (Subtype.ext hg.symm)⟩

private theorem signed_translation (g : SL(2,ℤ)) (h : g 1 0 = 0) :
    ∃ k : ℤ, g = T^k ∨ g = -(T^k) := by
  have det := g.det_coe
  rw [det_fin_two,h, mul_zero,sub_zero] at det
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' det with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · refine ⟨g 0 1, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow,ha,h,hd]
  · refine ⟨-(g 0 1), Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow,ha,h,hd]

/-- The double-coset criterion, expressed in the integral modular group. -/
theorem gammaZeroCusp_eq_iff_translation (g h : SL(2,ℤ)) :
    gammaZeroCusp N g = gammaZeroCusp N h ↔ ∃ k : ℤ, g*T^k*h⁻¹ ∈ Gamma0 N := by
  constructor
  · intro e
    obtain ⟨⟨_,a,ha,rfl⟩,he⟩ := Quotient.exact e
    have action : mapGL ℝ a • (mapGL ℝ h • (∞ : OnePoint ℝ)) = mapGL ℝ g • (∞ : OnePoint ℝ) :=
      congrArg Subtype.val he
    let m := g⁻¹*a*h
    have fix : mapGL ℝ m • (∞ : OnePoint ℝ) = ∞ := by
      simp [m, mul_smul, action]
    have hc : m 1 0 = 0 := by
      have hh : ((m 1 0 : ℤ) : ℝ) = 0 := OnePoint.smul_infty_eq_self_iff.mp fix
      exact_mod_cast hh
    obtain ⟨k,eqn|eqn⟩ := signed_translation m hc
    · exact ⟨k, by simpa [← eqn, m, mul_assoc] using ha⟩
    · have e' : T^k = -m := by simp [eqn]
      refine ⟨k, ?_⟩
      rw [e']
      have neg : -(g*m*h⁻¹) ∈ Gamma0 N := by
        apply Gamma0_mem.mpr
        simpa [m, mul_assoc] using congrArg Neg.neg (Gamma0_mem.mp ha)
      simpa using neg
  · rintro ⟨k,hk⟩
    apply Quotient.sound
    refine ⟨⟨_, ⟨_, hk, rfl⟩⟩, Subtype.ext ?_⟩
    change mapGL ℝ (g*T^k*h⁻¹) • (mapGL ℝ h • (∞ : OnePoint ℝ)) = mapGL ℝ g • (∞ : OnePoint ℝ)
    have fix : mapGL ℝ (T^k) • (∞ : OnePoint ℝ) = ∞ := by
      rw [OnePoint.smul_infty_eq_self_iff]
      change (((T^k : SL(2,ℤ)) 1 0 : ℤ) : ℝ) = 0
      rw [coe_T_zpow]; simp
    simp [mul_smul, fix, -map_zpow]

private theorem lower_translation (g h : SL(2,ℤ)) (k : ℤ) :
    (g*T^k*h⁻¹) 1 0 = g 1 0*h 1 1 - g 1 1*h 1 0 - k*(g 1 0*h 1 0) := by
  simp [Matrix.adjugate_fin_two,
    coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem gammaZeroCusp_eq_iff_divides (g h : SL(2,ℤ)) :
    gammaZeroCusp N g = gammaZeroCusp N h ↔ ∃ k : ℤ,
      (N : ℤ) ∣ g 1 0*h 1 1 - g 1 1*h 1 0 - k*(g 1 0*h 1 0) := by
  simp only [gammaZeroCusp_eq_iff_translation, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    lower_translation]

/-- The greatest common divisor of the denominator and N is intrinsic to
the orbit. This also applies when the representative is ∞. -/
theorem cuspLevelDivisor_eq_of_orbit {g h : SL(2,ℤ)}
    (e : gammaZeroCusp N g = gammaZeroCusp N h) :
    cuspLevelDivisor N (NeZero.pos _) g = cuspLevelDivisor N (NeZero.pos _) h := by
  have oneWay (g h : SL(2,ℤ)) (eqn : gammaZeroCusp N g = gammaZeroCusp N h) :
      N.gcd (g 1 0).natAbs ∣ N.gcd (h 1 0).natAbs := by
    let s := N.gcd (g 1 0).natAbs
    have hN : (s : ℤ) ∣ N := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)
    have hg : (s : ℤ) ∣ g 1 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
    obtain ⟨k,hk⟩ := (gammaZeroCusp_eq_iff_divides g h).mp eqn
    have hd := hN.trans hk
    have co : IsCoprime (s : ℤ) (g 1 1) :=
      (ModularGroup.bottom_row_coprime g).of_isCoprime_of_dvd_left hg
    have mul : (s : ℤ) ∣ g 1 1 * h 1 0 := by
      have hh := dvd_sub (dvd_sub (hg.mul_right (h 1 1)) (dvd_mul_of_dvd_right (hg.mul_right (h 1 0)) k)) hd
      convert hh using 1
      ring
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (Int.natCast_dvd.mp (co.dvd_of_dvd_mul_left mul))
  exact Subtype.ext (Nat.dvd_antisymm (oneWay g h e) (oneWay h g e.symm))

private theorem linear_congruence (A s : ℕ) (d : ℤ) :
    (∃ k : ℤ, (A : ℤ) ∣ d - k*s) ↔ (A.gcd s : ℤ) ∣ d := by
  constructor
  · rintro ⟨k,h⟩
    have hA : (A.gcd s : ℤ) ∣ A := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)
    have hs : (A.gcd s : ℤ) ∣ s := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)
    simpa using dvd_add (hA.trans h) (hs.mul_left k)
  · rintro ⟨v,hv⟩
    refine ⟨A.gcdB s * v, A.gcdA s * v, ?_⟩
    rw [hv, Nat.gcd_eq_gcd_ab A s]
    ring

/-- Among matrices with fixed bottom-left entry s dividing N, cusp equality
is precisely equality of the two bottom-right entries modulo gcd(N/s,s). -/
theorem gammaZeroCusp_eq_iff_fixed_denominator {s : ℕ} (hs : s ∣ N)
    (g h : SL(2,ℤ)) (hg : g 1 0 = s) (hh : h 1 0 = s) :
    gammaZeroCusp N g = gammaZeroCusp N h ↔
      (g 1 1 : ZMod ((N/s).gcd s)) = h 1 1 := by
  have spos := Nat.pos_of_dvd_of_pos hs (NeZero.pos N)
  have s0 : (s : ℤ) ≠ 0 := by exact_mod_cast spos.ne'
  have prod : (N : ℤ) = (s : ℤ)*(N/s : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hs).symm
  rw [gammaZeroCusp_eq_iff_divides, hg, hh, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have each (k : ℤ) : (N : ℤ) ∣ (s:ℤ)*h 1 1-g 1 1*s-k*(s*s) ↔
      ((N/s : ℕ) : ℤ) ∣ h 1 1-g 1 1-k*s := by
    rw [prod, show (s:ℤ)*h 1 1-g 1 1*s-k*(s*s) = s*(h 1 1-g 1 1-k*s) by ring]
    exact mul_dvd_mul_iff_left s0
  simp only [each]
  exact linear_congruence _ _ _

private theorem normalize_bottom_row (g : SL(2,ℤ)) {s : ℕ} (hs : s ∣ N) (v : (ZMod N)ˣ)
    (hc : (g 1 0 : ZMod N) = v.val * s) : ∃ h : SL(2,ℤ), h 1 0 = s ∧
    (h 1 1 : ZMod N) = (↑v⁻¹ : ZMod N) * (g 1 1 : ZMod N) ∧ gammaZeroCusp N g = gammaZeroCusp N h := by
  let π := ZMod.castHom hs (ZMod s)
  obtain ⟨D,hD⟩ := ZMod.intCast_surjective ((↑v⁻¹ : ZMod N) * (g 1 1 : ZMod N))
  have hcs : (g 1 0 : ZMod s) = 0 := by
    have eqn := congrArg π hc
    simpa only [map_intCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero] using eqn
  have hdunit : IsUnit (g 1 1 : ZMod s) := by
    have eqn := (ModularGroup.bottom_row_coprime g).map (Int.castRingHom (ZMod s))
    exact isCoprime_zero_left.mp (by simpa [hcs] using eqn)
  have hDs : (D : ZMod s) = π (↑v⁻¹) * (g 1 1 : ZMod s) := by
    simpa only [map_intCast, map_mul] using congrArg π hD
  have hco : IsCoprime (s : ℤ) D := (ZMod.isUnit_intCast_iff_isCoprime D s).mp
    (hDs ▸ ((v⁻¹.isUnit.map π).mul hdunit))
  obtain ⟨h,hc',hd'⟩ := hco.exists_SL2_row 1
  refine ⟨h,hc', hd' ▸ hD, (gammaZeroCusp_eq_iff_divides g h).mpr ⟨0,?_⟩⟩
  rw [zero_mul,sub_zero,hc',hd', ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hc,hD]
  simp [mul_assoc, mul_left_comm, mul_comm]

/-- Every cusp has a representative whose bottom-left entry is a positive
divisor of the level. Scaling the bottom row by a unit modulo N changes
neither its primitivity nor the resulting cusp orbit. -/
theorem exists_denominator_representative (g : SL(2,ℤ)) :
    ∃ (s : LevelDivisors N) (h : SL(2,ℤ)), h 1 0 = s.val ∧ gammaZeroCusp N g = gammaZeroCusp N h := by
  obtain ⟨s,hs,u,⟨v,rfl⟩,hc⟩ := ZMod.eq_unit_mul_divisor (g 1 0 : ZMod N)
  obtain ⟨h,h0,_,he⟩ := normalize_bottom_row g hs v hc
  exact ⟨⟨s,Nat.mem_divisors.mpr ⟨hs,NeZero.ne N⟩⟩,h,h0,he⟩

/-- The residue invariant at fixed denominator, naturally a unit. -/
abbrev CuspResidue (N : ℕ) (s : LevelDivisors N) := (ZMod ((N/s.val).gcd s.val))ˣ

omit [NeZero N] in
theorem exists_label_rep (s : LevelDivisors N) (a : CuspResidue N s) :
    ∃ g : SL(2,ℤ), g 1 0 = s.val ∧ (g 1 1 : ZMod ((N/s.val).gcd s.val)) = ↑a := by
  let _ : NeZero s.val := ⟨(Nat.pos_of_mem_divisors s.property).ne'⟩
  let hm := Nat.gcd_dvd_right (N/s.val) s.val
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hm a
  obtain ⟨D,hD⟩ := ZMod.intCast_surjective (v : ZMod s.val)
  have co := (ZMod.isUnit_intCast_iff_isCoprime D s.val).mp (hD ▸ v.isUnit)
  obtain ⟨g,h0,h1⟩ := co.exists_SL2_row 1
  refine ⟨g,h0,?_⟩
  rw [h1, ← hv]
  change _ = ZMod.castHom hm _ (v : ZMod s.val)
  rw [← hD, map_intCast]

/-- The matrix constructed by lifting a unit residue to a primitive row. -/
def cuspMatrixOfResidue (s : LevelDivisors N) (a : CuspResidue N s) : SL(2,ℤ) :=
  (exists_label_rep s a).choose

omit [NeZero N] in
theorem cuspMatrixOfResidue_spec (s : LevelDivisors N) (a : CuspResidue N s) :
    (cuspMatrixOfResidue s a) 1 0 = s.val ∧
      ((cuspMatrixOfResidue s a) 1 1 : ZMod ((N/s.val).gcd s.val)) = ↑a :=
  (exists_label_rep s a).choose_spec

/-- Parametrization of cusp orbits by a divisor and a unit modulo gcd(s,N/s). -/
def cuspOfLabel (t : (s : LevelDivisors N) × CuspResidue N s) : GammaZeroCusps N :=
  gammaZeroCusp N (cuspMatrixOfResidue t.1 t.2)

private theorem denominator_of_rep {s : LevelDivisors N} {g : SL(2,ℤ)}
    (hs : g 1 0 = s.val) : cuspLevelDivisor N (NeZero.pos _) g = s := by
  apply Subtype.ext
  change N.gcd (g 1 0).natAbs = s.val
  rw [hs, Int.natAbs_natCast, Nat.gcd_eq_right (Nat.dvd_of_mem_divisors s.property)]

theorem cuspOfLabel_bijective : Function.Bijective (cuspOfLabel (N := N)) := by
  constructor
  · rintro ⟨s,a⟩ ⟨t,b⟩ e
    obtain ⟨ha,ha'⟩ := cuspMatrixOfResidue_spec s a
    obtain ⟨hb,hb'⟩ := cuspMatrixOfResidue_spec t b
    have eqd := cuspLevelDivisor_eq_of_orbit e
    rw [denominator_of_rep ha, denominator_of_rep hb] at eqd
    subst t
    have eqb := (gammaZeroCusp_eq_iff_fixed_denominator (Nat.dvd_of_mem_divisors s.property) _ _ ha hb).mp e
    rw [ha',hb'] at eqb
    exact congrArg (Sigma.mk s) (Units.ext eqb)
  · intro c
    obtain ⟨g,rfl⟩ := gammaZeroCusp_surjective (N := N) c
    obtain ⟨s,h,hs,he⟩ := exists_denominator_representative (N := N) g
    let m := (N/s.val).gcd s.val
    have hco : IsCoprime (m : ℤ) (h 1 1) := (ModularGroup.bottom_row_coprime h).of_isCoprime_of_dvd_left
      (hs ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
    let unit := (ZMod.isUnit_intCast_iff_isCoprime (h 1 1) m).mpr hco
    let a : CuspResidue N s := unit.unit
    obtain ⟨h0,h1⟩ := cuspMatrixOfResidue_spec s a
    refine ⟨⟨s,a⟩,Eq.trans ?_ he.symm⟩
    exact (gammaZeroCusp_eq_iff_fixed_denominator (Nat.dvd_of_mem_divisors s.property) _ _ h0 hs).mpr
      (h1.trans unit.unit_spec)

/-- The cusp classification on mathlib's actual space of cusp orbits. -/
def gammaZeroCuspEquiv (N : ℕ) [NeZero N] :
    GammaZeroCusps N ≃ (s : LevelDivisors N) × CuspResidue N s :=
  (Equiv.ofBijective cuspOfLabel cuspOfLabel_bijective).symm

/-- Denominator of an actual cusp orbit, with values the positive divisors of N. -/
def orbitDenominator (x : GammaZeroCusps N) : LevelDivisors N := (gammaZeroCuspEquiv N x).1

@[simp] theorem gammaZeroCuspEquiv_cuspOfLabel (t : (s : LevelDivisors N) × CuspResidue N s) :
    gammaZeroCuspEquiv N (cuspOfLabel t) = t :=
  (gammaZeroCuspEquiv N).apply_symm_apply t

@[simp] theorem orbitDenominator_matrix (g : SL(2,ℤ)) :
    orbitDenominator (gammaZeroCusp N g) = cuspLevelDivisor N (NeZero.pos _) g := by
  obtain ⟨⟨s,a⟩,he⟩ := cuspOfLabel_bijective.2 (gammaZeroCusp N g)
  have e := cuspLevelDivisor_eq_of_orbit he
  rw [denominator_of_rep (cuspMatrixOfResidue_spec s a).1] at e
  rw [← he,orbitDenominator,gammaZeroCuspEquiv_cuspOfLabel]
  exact e

/-- The fiber of the denominator map is identified with the indicated group of units. -/
def denominatorFiberEquiv (s : LevelDivisors N) :
    {x : GammaZeroCusps N // orbitDenominator x = s} ≃ CuspResidue N s := by
  let V := fun t : (s : LevelDivisors N) × CuspResidue N s ↦ t.1 = s
  refine ((gammaZeroCuspEquiv N).subtypeEquivOfSubtype (p := V)).trans ?_
  refine ⟨fun t ↦ t.property ▸ t.val.2, fun a ↦ ⟨⟨s,a⟩, rfl⟩, ?_, fun _ ↦ rfl⟩
  rintro ⟨⟨t,a⟩, ht⟩
  change t = s at ht
  subst t
  rfl

instance residueModulusNeZero (s : LevelDivisors N) : NeZero ((N/s.val).gcd s.val) :=
  ⟨(Nat.gcd_pos_of_pos_right _ (Nat.pos_of_mem_divisors s.property)).ne'⟩

/-- The multiplicity used by the eta order matrix counts genuine cusp representatives. -/
theorem card_denominator_fiber (s : LevelDivisors N) :
    Nat.card {x : GammaZeroCusps N // orbitDenominator x = s} = cuspMultiplicity N s.val := by
  rw [Nat.card_congr (denominatorFiberEquiv s)]
  change Nat.card (ZMod ((N/s.val).gcd s.val))ˣ = _
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, cuspMultiplicity, Nat.gcd_comm]

noncomputable instance gammaZeroCuspsFintype : Fintype (GammaZeroCusps N) :=
  Fintype.ofFinite _

theorem sum_over_cusps_by_denominator (y : LevelDivisors N → ℤ) :
    ∑ x : GammaZeroCusps N, y (orbitDenominator x) =
      ∑ s : LevelDivisors N, (cuspMultiplicity N s.val : ℤ) * y s := by
  classical
  calc
    _ = ∑ t : (s : LevelDivisors N) × CuspResidue N s, y t.1 :=
      Equiv.sum_comp (gammaZeroCuspEquiv N) _
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      change ∑ _ : (ZMod ((N/s.val).gcd s.val))ˣ, y s = _
      simp [ZMod.card_units_eq_totient, cuspMultiplicity, Nat.gcd_comm]

/-- Every degree-zero divisor on the actual cusp orbits whose coefficients
are constant on each denominator fiber has a uniform positive multiple
given by the cusp orders of a single weight-zero eta quotient. -/
theorem exists_etaProduct_of_orbit_divisor (N : ℕ) [NeZero N] :
    ∃ m : ℤ, 0 < m ∧ ∀ Z : GammaZeroCusps N → ℤ,
      (∑ x, Z x) = 0 →
      (∀ x y : GammaZeroCusps N, orbitDenominator x = orbitDenominator y → Z x = Z y) →
      ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ ∀ g : SL(2,ℤ),
        let F := UpperHalfPlane.cuspFunction (gammaZeroCuspWidth N g)
          (fun z : UpperHalfPlane ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
        MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = (m * Z (gammaZeroCusp N g) : ℤ) := by
  obtain ⟨m,hm,hm'⟩ := exists_etaProduct_at_all_cusps N (NeZero.pos N)
  refine ⟨m,hm,fun Z hdeg hinv ↦ ?_⟩
  let y (s : LevelDivisors N) := Z (cuspOfLabel ⟨s,1⟩)
  have hy (x : GammaZeroCusps N) : y (orbitDenominator x) = Z x := by
    apply hinv
    simp [orbitDenominator]
  have degree : ∑ s, (cuspMultiplicity N s.val : ℤ) * y s = 0 := by
    rw [← sum_over_cusps_by_denominator, ← hdeg]
    exact Finset.sum_congr rfl (fun x _ ↦ hy x)
  obtain ⟨a,ha,h⟩ := hm' y degree
  refine ⟨a,ha,fun g ↦ ?_⟩
  simpa only [← orbitDenominator_matrix,hy] using h g

/-- Multiplication of the residue invariant by a unit of the cyclotomic level. -/
def scaleCuspLabel (u : (ZMod N)ˣ) (p : (s : LevelDivisors N) × CuspResidue N s) :
    (s : LevelDivisors N) × CuspResidue N s :=
  ⟨p.1, ZMod.unitsMap ((Nat.gcd_dvd_right (N/p.1.val) p.1.val).trans
    (Nat.dvd_of_mem_divisors p.1.property)) u * p.2⟩

def cyclotomicCusp (u : (ZMod N)ˣ) (x : GammaZeroCusps N) : GammaZeroCusps N :=
  cuspOfLabel (scaleCuspLabel u (gammaZeroCuspEquiv N x))

@[simp] theorem cyclotomicCusp_label (u : (ZMod N)ˣ) (s : LevelDivisors N) (a : CuspResidue N s) :
    cyclotomicCusp u (cuspOfLabel ⟨s,a⟩) =
      cuspOfLabel ⟨s, ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans
        (Nat.dvd_of_mem_divisors s.property)) u * a⟩ := by
  unfold cyclotomicCusp
  rw [gammaZeroCuspEquiv_cuspOfLabel]
  rfl

@[simp] theorem orbitDenominator_cyclotomicCusp (u : (ZMod N)ˣ) (x : GammaZeroCusps N) :
    orbitDenominator (cyclotomicCusp u x) = orbitDenominator x := by
  simp [cyclotomicCusp,orbitDenominator,scaleCuspLabel]

/-- A denominator fiber is a single orbit for multiplication by residues of
units modulo N, including when N is not squarefree. -/
theorem exists_cyclotomicCusp_eq_iff (x y : GammaZeroCusps N) :
    (∃ u : (ZMod N)ˣ, cyclotomicCusp u x = y) ↔ orbitDenominator x = orbitDenominator y := by
  constructor
  · rintro ⟨u,rfl⟩
    simp
  · obtain ⟨⟨s,a⟩,rfl⟩ := cuspOfLabel_bijective.2 x
    obtain ⟨⟨t,b⟩,rfl⟩ := cuspOfLabel_bijective.2 y
    simp only [orbitDenominator,gammaZeroCuspEquiv_cuspOfLabel]
    rintro rfl
    let hd := (Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)
    obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (b / a)
    exact ⟨u, by simp [hu]⟩

/-- The exact residue parameter recovered from a primitive bottom row mod N. -/
theorem cusp_label_of_scaled_row (g : SL(2,ℤ)) (s : LevelDivisors N) (v : (ZMod N)ˣ)
    (hc : (g 1 0 : ZMod N) = v.val * s.val) :
    let hd := (Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)
    ∃ a : CuspResidue N s, gammaZeroCusp N g = cuspOfLabel ⟨s,a⟩ ∧
      a.val = ↑(ZMod.unitsMap hd v⁻¹) * (g 1 1 : ZMod ((N/s.val).gcd s.val)) := by
  obtain ⟨h,hh,hd',he⟩ := normalize_bottom_row g (Nat.dvd_of_mem_divisors s.property) v hc
  let m := (N/s.val).gcd s.val
  let hd := (Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)
  let π := ZMod.castHom hd (ZMod m)
  have co : IsCoprime (m : ℤ) (h 1 1) := (ModularGroup.bottom_row_coprime h).of_isCoprime_of_dvd_left
    (hh ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
  let u := (ZMod.isUnit_intCast_iff_isCoprime (h 1 1) m).mpr co
  obtain ⟨hc',hdc⟩ := cuspMatrixOfResidue_spec s u.unit
  refine ⟨u.unit,he.trans ((gammaZeroCusp_eq_iff_fixed_denominator (Nat.dvd_of_mem_divisors s.property)
    _ _ hh hc').mpr (u.unit_spec.symm.trans hdc.symm)),?_⟩
  rw [u.unit_spec]
  change _ = π (v⁻¹ : (ZMod N)ˣ).val * _
  simpa only [map_mul,map_intCast] using congrArg π hd'

/-- In terms of the primitive first column (A,C), with C ≡ v·s mod N,
the inverse cusp label is v·A modulo gcd(s,N/s). -/
theorem cusp_label_of_first_column (g : SL(2,ℤ)) (s : LevelDivisors N) (v : (ZMod N)ˣ)
    (hc : (g 1 0 : ZMod N) = v.val * s.val) :
    let hd := (Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)
    ∃ a : CuspResidue N s, gammaZeroCusp N g = cuspOfLabel ⟨s,a⟩ ∧
      (a⁻¹).val = (ZMod.unitsMap hd v).val * (g 0 0 : ZMod ((N/s.val).gcd s.val)) := by
  let m := (N/s.val).gcd s.val
  let hs : m ∣ s.val := Nat.gcd_dvd_right ..
  let hd := hs.trans (Nat.dvd_of_mem_divisors s.property)
  let π := ZMod.castHom hd (ZMod m)
  let ρ := ZMod.unitsMap hd
  have zero : (s.val : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hs
  have hc0 : (g 1 0 : ZMod m) = 0 := by
    simpa only [map_intCast,map_mul,map_natCast,zero,mul_zero] using congrArg π hc
  have det : (g 0 0 : ZMod m) * (g 1 1 : ZMod m) = 1 := by
    have e := g.det_coe
    rw [Matrix.det_fin_two] at e
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one,hc0,mul_zero,sub_zero] using
      congrArg (fun i : ℤ ↦ (i : ZMod m)) e
  obtain ⟨a,ha,lab⟩ := cusp_label_of_scaled_row g s v hc
  refine ⟨a,ha,?_⟩
  apply a.isUnit.mul_left_inj.mp
  rw [Units.inv_mul,lab]
  change 1 = (ρ v).val * (g 0 0 : ZMod m) * ((ρ v⁻¹).val * (g 1 1 : ZMod m))
  rw [show (ρ v).val * (g 0 0 : ZMod m) * ((ρ v⁻¹).val * (g 1 1 : ZMod m)) =
    ((ρ v).val * (ρ v⁻¹).val) * ((g 0 0 : ZMod m) * (g 1 1 : ZMod m)) by ring,det]
  simp

/-- Changing a primitive column by the two diagonal factors w and v,
modulo the corresponding cusp moduli, scales the inverse cusp label by wv. -/
theorem cusp_of_scaled_first_column (s : LevelDivisors N) (g h : SL(2,ℤ)) (v w : (ZMod N)ˣ)
    (hg : g 1 0 = s.val) (hc : (h 1 0 : ZMod N) = v.val * s.val)
    (ht : (h 0 0 : ZMod ((N/s.val).gcd s.val)) =
      (ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)) w).val *
      (g 0 0 : ZMod ((N/s.val).gcd s.val))) :
    gammaZeroCusp N h = cyclotomicCusp (v*w)⁻¹ (gammaZeroCusp N g) := by
  let ρ := ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property))
  obtain ⟨a,ha,eqA⟩ := cusp_label_of_first_column g s 1 (by simp [hg])
  obtain ⟨b,hb,eqB⟩ := cusp_label_of_first_column h s v hc
  have eqi : b⁻¹ = ρ (v*w)*a⁻¹ := by
    apply Units.ext
    simp only [map_one, Units.val_one, one_mul] at eqA
    rw [Units.val_mul,eqB,ht,eqA]
    simp only [map_mul,Units.val_mul,mul_assoc,ρ]
  rw [ha,hb,cyclotomicCusp_label]
  apply congrArg (fun e : CuspResidue N s ↦ cuspOfLabel ⟨s,e⟩)
  simpa [ρ,mul_comm] using congrArg Inv.inv eqi

omit [NeZero N] in
private theorem reduced_good_unit {r : ℕ} (cop : r.Coprime N) (s : LevelDivisors N) :
    (ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property))
      (ZMod.unitOfCoprime r cop)).val = (r : ZMod ((N/s.val).gcd s.val)) := by
  change ZMod.castHom ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property)) (ZMod ((N/s.val).gcd s.val)) (ZMod.unitOfCoprime r cop).val = _
  rw [ZMod.coe_unitOfCoprime,map_natCast]

/-- The diagonal good Hecke representative (r,0;0,1) on a normalized cusp.
The first column of h is the primitive representative of the resulting cusp. -/
theorem hecke_diagonal_cusp {r : ℕ} (cop : r.Coprime N) (s : LevelDivisors N) (g h : SL(2,ℤ))
    (hg : g 1 0 = s.val) (ht : h 0 0 = r*g 0 0) (hc : h 1 0 = s.val) :
    gammaZeroCusp N h = cyclotomicCusp (ZMod.unitOfCoprime r cop)⁻¹ (gammaZeroCusp N g) := by
  simpa only [one_mul] using cusp_of_scaled_first_column s g h 1 (ZMod.unitOfCoprime r cop) hg
    (by simp [hc]) (by rw [ht,reduced_good_unit]; push_cast; rfl)

/-- The upper triangular representative (1,j;0,r) with primitive column
(A+j·s,r·s) multiplies the cusp residue by the inverse of r. -/
theorem hecke_upper_primitive_cusp {r : ℕ} (cop : r.Coprime N) (s : LevelDivisors N)
    (g h : SL(2,ℤ)) (j : ℤ) (hg : g 1 0 = s.val)
    (ht : h 0 0 = g 0 0+j*s.val) (hc : h 1 0 = r*s.val) :
    gammaZeroCusp N h = cyclotomicCusp (ZMod.unitOfCoprime r cop)⁻¹ (gammaZeroCusp N g) := by
  have zero : (s.val : ZMod ((N/s.val).gcd s.val)) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (Nat.gcd_dvd_right ..)
  simpa only [mul_one] using cusp_of_scaled_first_column s g h (ZMod.unitOfCoprime r cop) 1 hg
    (by simp [hc]) (by simp [ht,zero])

/-- If r divides A+j·s, the primitive output column is ((A+j·s)/r,s).
This exceptional representative multiplies the residue by r. -/
theorem hecke_upper_reduced_cusp {r : ℕ} (cop : r.Coprime N) (s : LevelDivisors N)
    (g h : SL(2,ℤ)) (j : ℤ) (hg : g 1 0 = s.val)
    (ht : r*h 0 0 = g 0 0+j*s.val) (hc : h 1 0 = s.val) :
    gammaZeroCusp N h = cyclotomicCusp (ZMod.unitOfCoprime r cop) (gammaZeroCusp N g) := by
  let m := (N/s.val).gcd s.val
  let u := ZMod.unitOfCoprime r cop
  let ρ := ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property))
  have zero : (s.val : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.gcd_dvd_right ..)
  have he : (ρ u).val * (h 0 0 : ZMod m) = (g 0 0 : ZMod m) := by
    rw [show (ρ u).val = (r : ZMod m) from reduced_good_unit cop s]
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_add,zero,mul_zero,add_zero] using
      congrArg (fun i : ℤ ↦ (i : ZMod m)) ht
  have eq : (h 0 0 : ZMod m) = (ρ u⁻¹).val * (g 0 0 : ZMod m) := by
    rw [← he, ← mul_assoc]
    simp
  simpa only [one_mul,inv_inv] using cusp_of_scaled_first_column s g h 1 u⁻¹ hg (by simp [hc]) eq

omit [NeZero N] in
/-- Exactly one of the translation representatives j mod r has a column
divisible by r, since its normalized denominator is prime to r. -/
theorem existsUnique_reducing_hecke_index {r : ℕ} (hr : r.Prime) (good : ¬ r ∣ N)
    (s : LevelDivisors N) (A : ℤ) : ∃! j : ZMod r, (A : ZMod r)+j*s.val = 0 := by
  have hs : s.val.Coprime r := (hr.coprime_iff_not_dvd.mpr (fun h ↦
    good (h.trans (Nat.dvd_of_mem_divisors s.property)))).symm
  let v := ZMod.unitOfCoprime s.val hs
  refine ⟨-(A : ZMod r)*(v⁻¹).val, ?_, ?_⟩
  · change (A : ZMod r) + (-(A : ZMod r)*(v⁻¹).val)*v.val = 0
    simp [mul_assoc]
  · intro j hj
    change (A : ZMod r)+j*v.val = 0 at hj
    have h : j*v.val = -(A : ZMod r) := by linear_combination hj
    rw [← h,mul_assoc,Units.mul_inv, mul_one]

/-- The prescribed primitive first column for a determinant-r Hecke representative.
The diagonal representative is indexed by none and translations by j modulo r. -/
def HeckeOutputColumn (r : ℕ) (s : LevelDivisors N) (g : SL(2,ℤ)) (i : Option (ZMod r))
    (h : SL(2,ℤ)) : Prop :=
  match i with
  | none => h 0 0 = r*g 0 0 ∧ h 1 0 = s.val
  | Option.some j =>
    let B := g 0 0 + (j.val : ℤ)*s.val
    if (r : ℤ) ∣ B then r*h 0 0 = B ∧ h 1 0 = s.val
    else h 0 0 = B ∧ h 1 0 = r*s.val

omit [NeZero N] in
/-- All the good Hecke representatives have an integral unimodular completion
after canceling the exceptional common factor r. -/
theorem exists_heckeOutputColumn {r : ℕ} (hr : r.Prime) (good : ¬ r ∣ N)
    (s : LevelDivisors N) (g : SL(2,ℤ)) (hg : g 1 0 = s.val) (i : Option (ZMod r)) :
    ∃ h, HeckeOutputColumn r s g i h := by
  have col : IsCoprime (g 0 0) (s.val : ℤ) := hg ▸ g.isCoprime_col 0
  have prime : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
  cases i with
  | none =>
    have rs : IsCoprime (r : ℤ) (s.val : ℤ) := prime.coprime_iff_not_dvd.mpr (fun h ↦
      good ((Int.natCast_dvd_natCast.mp h).trans (Nat.dvd_of_mem_divisors s.property)))
    exact (rs.mul_left col).exists_SL2_col 0
  | some j =>
    let B := g 0 0 + (j.val : ℤ)*s.val
    have Bs : IsCoprime B (s.val : ℤ) := by simpa [B] using col
    change ∃ h : SL(2,ℤ), if (r : ℤ) ∣ B then _ else _
    split
    · rename_i div
      obtain ⟨X,hX⟩ := div
      have Xs : IsCoprime X (s.val : ℤ) := Bs.of_isCoprime_of_dvd_left ⟨r,hX.trans (mul_comm ..)⟩
      obtain ⟨h,h0,h1⟩ := Xs.exists_SL2_col 0
      exact ⟨h,by simpa [h0] using hX.symm,h1⟩
    · rename_i ndiv
      exact ((prime.coprime_iff_not_dvd.mpr ndiv).symm.mul_right Bs).exists_SL2_col 0

/-- The exceptional index has output multiplier r, all r other indices have
multiplier r⁻¹, independently of the choice of unimodular completion. -/
theorem heckeOutputColumn_cusp {r : ℕ} (hr : r.Prime) (good : ¬ r ∣ N)
    (s : LevelDivisors N) (g : SL(2,ℤ)) (hg : g 1 0 = s.val) :
    ∃ e : ZMod r, ∀ (i : Option (ZMod r)) (h : SL(2,ℤ)), HeckeOutputColumn r s g i h →
      let u := ZMod.unitOfCoprime r (hr.coprime_iff_not_dvd.mpr good)
      gammaZeroCusp N h = cyclotomicCusp (if i = Option.some e then u else u⁻¹) (gammaZeroCusp N g) := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨e,he,uniq⟩ := existsUnique_reducing_hecke_index hr good s (g 0 0)
  refine ⟨e,?_⟩
  rintro (_|j) h col
  · simpa only [reduceCtorEq,ite_false] using hecke_diagonal_cusp (hr.coprime_iff_not_dvd.mpr good) s g h hg col.1 col.2
  · have test : ((r : ℤ) ∣ g 0 0+(j.val : ℤ)*s.val) ↔ j = e := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact ⟨uniq j,fun h ↦ h ▸ he⟩
    by_cases hj : j = e
    · have co := test.mpr hj
      simp only [HeckeOutputColumn,ite_eq_left co] at col
      simpa [hj] using hecke_upper_reduced_cusp
        (hr.coprime_iff_not_dvd.mpr good) s g h j.val hg col.1 col.2
    · have co := mt test.mp hj
      simp only [HeckeOutputColumn,ite_eq_right co] at col
      simpa only [Option.some.injEq,ite_eq_right hj] using hecke_upper_primitive_cusp
        (hr.coprime_iff_not_dvd.mpr good) s g h j.val hg col.1 col.2

/-- Comparison of compact divisors with their coefficients at actual cusp
orbits, together with rational lifting of weight-zero eta products. -/
structure CuspDivisorComparison (N : ℕ) [NeZero N] {F D Y : Type*}
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y] (principal : F →+ D) (restrict : D →+ Y) where
  orders : D →+ (GammaZeroCusps N → ℤ)
  detects : ∀ d, restrict d = 0 → orders d = 0 → d = 0
  degree : ∀ d, restrict d = 0 → ∑ x, orders d x = 0
  rational : ∀ d, restrict d = 0 → ∀ u x, orders d (cyclotomicCusp u x) = orders d x
  etaLift : ∀ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 → ∃ f : F, restrict (principal f) = 0 ∧
    ∀ g : SL(2,ℤ), orders (principal f) (gammaZeroCusp N g) =
      etaCuspOrder (gammaZeroCuspWidth N g) N a g

namespace CuspDivisorComparison

variable {F D Y : Type*} [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    {principal : F →+ D} {restrict : D →+ Y}

/-- Use the q-expansion principle already required by the level induction
to lift eta products. The remaining analytic comparison is the ordinary
valuation of a represented function in a local parameter at the cusp. -/
def ofAnalytic {ℓ : ℕ} [Fact ℓ.Prime] {pat : F →+ (ℕ → ZMod ℓ)}
    (A : LargePrime.AnalyticComparison ℓ N (restrict.comp principal) pat)
    (ord : D →+ (GammaZeroCusps N → ℤ))
    (det : ∀ d, restrict d = 0 → ord d = 0 → d = 0)
    (deg : ∀ d, restrict d = 0 → ∑ x, ord d x = 0)
    (rat : ∀ d, restrict d = 0 → ∀ u x, ord d (cyclotomicCusp u x) = ord d x)
    (atCusp : ∀ f H, A.represents f H → ∀ g : SL(2,ℤ),
      meromorphicOrderAt (UpperHalfPlane.cuspFunction (gammaZeroCuspWidth N g)
        (fun z : UpperHalfPlane ↦ H (g • z))) 0 = (ord (principal f) (gammaZeroCusp N g) : ℤ)) :
    CuspDivisorComparison N principal restrict where
  orders := ord
  detects := det
  degree := deg
  rational := rat
  etaLift a weight := by
    let r := fun d ↦ 24*a d
    let b := ∑ d ∈ N.divisors, (d : ℤ)*a d
    have hb : ∑ d ∈ N.divisors, (d : ℤ)*r d = 24*b := by
      simp [r,b,Finset.mul_sum, mul_left_comm]
    obtain ⟨u,h1,hu⟩ := normalizedEtaProduct_qExpansion_integral N r b hb
    have cusp := fun g ↦ etaProduct_order_at_gammaZero_cusp N (NeZero.pos N) g a weight
    have inv := etaProduct_invariant N r (by simp [r,← Finset.mul_sum, weight]) (fun d ↦ ⟨a d,rfl⟩)
    obtain ⟨f,hf⟩ := A.rationalLift _ b u (etaProduct_holomorphic N r) (etaProduct_ne_zero N r)
      inv (fun g ↦ (cusp g).1) h1 (analyticAt_normalizedEtaProduct N r b hb) hu
    refine ⟨f,A.open_divisor _ _ hf (etaProduct_holomorphic N r) (etaProduct_ne_zero N r), fun g ↦ ?_⟩
    exact_mod_cast (atCusp f _ hf g).symm.trans (cusp g).2

/-- A single integer depending only on the level annihilates every class
of a rational degree-zero cuspidal divisor. -/
theorem uniform_cuspidal_multiple (C : CuspDivisorComparison N principal restrict) :
    ∃ m : ℤ, 0 < m ∧ ∀ d, restrict d = 0 → ∃ f : F, principal f = m • d := by
  obtain ⟨m, hm, eta⟩ := exists_etaProduct_of_orbit_divisor N
  refine ⟨m,hm,fun d hd ↦ ?_⟩
  have inv (x y : GammaZeroCusps N) (hxy : orbitDenominator x = orbitDenominator y) :
      C.orders d x = C.orders d y := by
    obtain ⟨u,hu⟩ := (exists_cyclotomicCusp_eq_iff x y).mpr hxy
    exact hu ▸ (C.rational d hd u x).symm
  obtain ⟨a,ha,h⟩ := eta (C.orders d) (C.degree d hd) inv
  obtain ⟨f,openf,hf⟩ := C.etaLift a ha
  refine ⟨f,sub_eq_zero.mp (C.detects _ (by simp [hd,openf]) ?_)⟩
  ext x
  obtain ⟨g,rfl⟩ := gammaZeroCusp_surjective (N := N) x
  simp only [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero]
  rw [hf g]
  have eh := (etaProduct_order_at_gammaZero_cusp N (NeZero.pos N) g a ha).2.symm.trans (h g).2
  exact_mod_cast eh

/-- Manin–Drinfeld for rational cuspidal divisor classes in the given
arithmetic presentation, derived from explicit eta quotients. -/
theorem maninDrinfeld (C : CuspDivisorComparison N principal restrict) (d : D) (hd : restrict d = 0) :
    IsOfFinAddOrder (QuotientAddGroup.mk' principal.range d) := by
  obtain ⟨m,hm,all⟩ := C.uniform_cuspidal_multiple
  obtain ⟨f,hf⟩ := all d hd
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨m.toNat, by omega, ?_⟩
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨f,?_⟩
  rwa [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hm.le]

/-- The cusp-to-cusp part of a correspondence at a good prime: multiplicities
in each denominator fiber, their covariance, degree, and the divisor
pushforward formula. The residues index actual cusp orbits via `cuspOfLabel`. -/
structure HeckeCorrespondence (C : CuspDivisorComparison N principal restrict) (r : ℕ) (T : D →+ D) where
  mult : ∀ s : LevelDivisors N, CuspResidue N s → CuspResidue N s → ℤ
  equivariant : ∀ s u a b, mult s (u*a) (u*b) = mult s a b
  rowDegree : ∀ s a, ∑ b, mult s a b = (r+1 : ℕ)
  supported : ∀ d, restrict d = 0 → restrict (T d) = 0
  pushforward : ∀ d, restrict d = 0 → ∀ s b,
    C.orders (T d) (cuspOfLabel ⟨s,b⟩) = ∑ a, mult s a b * C.orders d (cuspOfLabel ⟨s,a⟩)

/-- Multiplicities of the two residue permutations for the good Hecke operator.
The inverse residue has multiplicity r and the direct residue has multiplicity one.
If the two agree, their contributions add. -/
def goodHeckeMultiplicity (r : ℕ) (u : (ZMod N)ˣ) (s : LevelDivisors N)
    (a b : CuspResidue N s) : ℤ :=
  let ρ := ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property))
  (if ρ u⁻¹ * a = b then (r : ℤ) else 0) + (if ρ u * a = b then 1 else 0)

open scoped Classical in
/-- Counting the primitive outputs of all r+1 representatives gives the
explicit Hecke multiplicity matrix on the actual Γ₀(N)-cusp orbits. -/
theorem goodHeckeMultiplicity_eq_sum_columns {r : ℕ} [NeZero r] (hr : r.Prime) (good : ¬ r ∣ N)
    (s : LevelDivisors N) (a b : CuspResidue N s) (H : Option (ZMod r) → SL(2,ℤ))
    (cols : ∀ i, HeckeOutputColumn r s (cuspMatrixOfResidue s a) i (H i)) :
    ∑ i, (if gammaZeroCusp N (H i) = cuspOfLabel ⟨s,b⟩ then (1:ℤ) else 0) =
      goodHeckeMultiplicity r (ZMod.unitOfCoprime r (hr.coprime_iff_not_dvd.mpr good)) s a b := by
  classical
  let u := ZMod.unitOfCoprime r (hr.coprime_iff_not_dvd.mpr good)
  let ρ := ZMod.unitsMap ((Nat.gcd_dvd_right (N/s.val) s.val).trans (Nat.dvd_of_mem_divisors s.property))
  let A : ℤ := if ρ u⁻¹ * a = b then 1 else 0
  let B : ℤ := if ρ u * a = b then 1 else 0
  have inject (c : CuspResidue N s) : cuspOfLabel ⟨s,c⟩ = cuspOfLabel ⟨s,b⟩ ↔ c = b := by
    rw [cuspOfLabel_bijective.1.eq_iff]
    simp
  obtain ⟨e,he⟩ := heckeOutputColumn_cusp hr good s _ (cuspMatrixOfResidue_spec s a).1
  have single (i : Option (ZMod r)) :
      (if gammaZeroCusp N (H i) = cuspOfLabel ⟨s,b⟩ then (1:ℤ) else 0) =
        (if i = Option.some e then B-A else 0) + A := by
    have eqn := he i (H i) (cols i)
    change gammaZeroCusp N (H i) = cyclotomicCusp (if i = Option.some e then u else u⁻¹)
      (cuspOfLabel ⟨s,a⟩) at eqn
    rw [eqn]
    by_cases hi : i = Option.some e
    · simp [hi,cyclotomicCusp_label,inject,B,ρ]
    · simp [hi,cyclotomicCusp_label,inject,A,ρ]
  simp_rw [single]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_option,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change B - A + ((r : ℤ)+1)*A = _
  rw [show B-A+((r:ℤ)+1)*A = (r:ℤ)*A+B by ring]
  change (r : ℤ) * (if ρ u⁻¹ * a = b then 1 else 0) + B =
    (if ρ u⁻¹ * a = b then (r : ℤ) else 0) + B
  split_ifs <;> simp

/-- The explicit Hecke matrix needs only the geometric identification of the
cuspidal pushforward and preservation of its support. -/
def HeckeCorrespondence.ofGoodPrime (C : CuspDivisorComparison N principal restrict)
    {r : ℕ} (hr : r.Prime) (good : ¬ r ∣ N) (T : D →+ D)
    (sup : ∀ d, restrict d = 0 → restrict (T d) = 0)
    (push : ∀ d, restrict d = 0 → ∀ s b,
      C.orders (T d) (cuspOfLabel ⟨s,b⟩) =
        ∑ a, goodHeckeMultiplicity r (ZMod.unitOfCoprime r (hr.coprime_iff_not_dvd.mpr good)) s a b *
          C.orders d (cuspOfLabel ⟨s,a⟩)) : HeckeCorrespondence C r T where
  mult := goodHeckeMultiplicity r (ZMod.unitOfCoprime r (hr.coprime_iff_not_dvd.mpr good))
  equivariant s u a b := by simp only [goodHeckeMultiplicity,mul_left_comm _ u, mul_right_inj]
  rowDegree s a := by classical simp [goodHeckeMultiplicity,Finset.sum_add_distrib]
  supported := sup
  pushforward := push

open scoped Classical in
/-- The raw pushforward along the standard r+1 upper triangular representatives.
Passing to the explicit residue multiplicities here uses the computation on
primitive integer columns. -/
def HeckeCorrespondence.ofPrimitiveColumns (C : CuspDivisorComparison N principal restrict)
    {r : ℕ} [NeZero r] (hr : r.Prime) (good : ¬ r ∣ N) (T : D →+ D)
    (sup : ∀ d, restrict d = 0 → restrict (T d) = 0)
    (push : ∀ (d : D), restrict d = 0 → ∀ (s : LevelDivisors N) (b : CuspResidue N s)
      (H : CuspResidue N s → Option (ZMod r) → SL(2,ℤ)),
      (∀ a i, HeckeOutputColumn r s (cuspMatrixOfResidue s a) i (H a i)) →
      C.orders (T d) (cuspOfLabel ⟨s,b⟩) =
        ∑ a, (∑ i, if gammaZeroCusp N (H a i) = cuspOfLabel ⟨s,b⟩ then (1:ℤ) else 0) *
          C.orders d (cuspOfLabel ⟨s,a⟩)) : HeckeCorrespondence C r T := by
  refine .ofGoodPrime C hr good T sup (fun d hd s b ↦ ?_)
  have ex (a : CuspResidue N s) (i : Option (ZMod r)) :=
    exists_heckeOutputColumn hr good s (cuspMatrixOfResidue s a) (cuspMatrixOfResidue_spec s a).1 i
  let H (a : CuspResidue N s) (i : Option (ZMod r)) := (ex a i).choose
  have col (a : CuspResidue N s) (i : Option (ZMod r)) := (ex a i).choose_spec
  rw [push d hd s b H col]
  apply Finset.sum_congr rfl
  intro a _
  rw [goodHeckeMultiplicity_eq_sum_columns hr good s a b (H a) (col a)]

/-- The incoming degree is the outgoing degree, since each denominator
fiber is a torsor. Thus the correspondence acts by r+1 on cusp divisors
invariant under cyclotomic units. -/
theorem HeckeCorrespondence.cusp_hecke {C : CuspDivisorComparison N principal restrict}
    {r : ℕ} {T : D →+ D} (Q : HeckeCorrespondence C r T) (e : D) (he : restrict e = 0) :
    T e = (r+1) • e := by
  apply sub_eq_zero.mp
  apply C.detects
  · simp [Q.supported e he,he]
  · ext x
    obtain ⟨⟨s,b⟩,rfl⟩ := cuspOfLabel_bijective.2 x
    have z (a : CuspResidue N s) :
        C.orders e (cuspOfLabel ⟨s,a⟩) = C.orders e (cuspOfLabel ⟨s,b⟩) := by
      obtain ⟨u,hu⟩ := (exists_cyclotomicCusp_eq_iff _ _).mpr
        (show orbitDenominator (cuspOfLabel ⟨s,a⟩) = orbitDenominator (cuspOfLabel ⟨s,b⟩) by simp [orbitDenominator])
      exact hu ▸ (C.rational e he u _).symm
    have deg : ∑ a, Q.mult s a b = (r+1 : ℕ) := by
      calc
        _ = ∑ a, Q.mult s 1 (b/a) := Finset.sum_congr rfl (fun a _ ↦ by
          simpa [div_eq_mul_inv,mul_comm] using (Q.equivariant s a⁻¹ a b).symm)
        _ = ∑ a, Q.mult s 1 a := Equiv.sum_comp (Equiv.divLeft b) _
        _ = _ := Q.rowDegree s 1
    simp only [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply, sub_eq_zero,
      Q.pushforward e he]
    calc
      _ = ∑ a, Q.mult s a b * C.orders e (cuspOfLabel ⟨s,b⟩) :=
        Finset.sum_congr rfl (fun a _ ↦ congrArg (Q.mult s a b * ·) (z a))
      _ = _ := by rw [← Finset.sum_mul,deg,nsmul_eq_mul]

end CuspDivisorComparison

end OggCES.J0
