module
public import OggCES.CDTWeakConstantDescent
public import OggCES.OrbitTowerSlash
public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.Localization.Integral

/-! Uniform coefficient denominators for polynomials in the arithmetic
j-orbit, with the exact rational-exponent Fourier embedding. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier Set Function

private def intExponent (w : ℕ) : ℤ →+ ℚ where
  toFun i := i/(w:ℚ)
  map_zero' := by simp
  map_add' a b := by simp [add_div]

private theorem intExponent_le {w : ℕ} (hw : 0<w) (a b : ℤ) :
    intExponent w a ≤ intExponent w b ↔ a ≤ b := by
  change (a:ℚ)/w ≤ (b:ℚ)/w ↔ _
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hw)]
  exact_mod_cast Iff.rfl

private def embedZ {w : ℕ} (hw : 0<w) : LaurentSeries ℂ →+* PuiseuxAmbient :=
  HahnSeries.embDomainRingHom (intExponent w)
    (fun a b e ↦ le_antisymm ((intExponent_le hw a b).mp e.le) ((intExponent_le hw b a).mp e.ge))
    (intExponent_le hw)

private theorem coeff_embedZ {w : ℕ} (hw : 0<w) (B : LaurentSeries ℂ) (i : ℤ) :
    (embedZ hw B).coeff (i/(w:ℚ)) = B.coeff i :=
  HahnSeries.embDomain_mk_coeff (f := intExponent w) _ (intExponent_le hw) (x := B) (a := i)

private theorem coeff_embedZ_off {w : ℕ} (hw : 0<w) (B : LaurentSeries ℂ) {a : ℚ}
    (ha : ∀ i : ℤ, (i:ℚ)/w ≠ a) : (embedZ hw B).coeff a = 0 :=
  HahnSeries.embDomain_of_notMem_range (by rintro ⟨i,h⟩; exact ha i h)

private theorem laurentAt_eq_embedding {w : ℕ} (hw : 0<w) (B : LaurentSeries ℂ) :
    laurentAt hw B=embedZ hw B := by
  have agrees (S : PowerSeries ℂ) : laurentAt hw (algebraMap _ (LaurentSeries ℂ) S) =
      embedZ hw (algebraMap _ (LaurentSeries ℂ) S) := by
    rw [laurentAt_series]
    apply HahnSeries.ext; funext a
    by_cases hit : ∃ i : ℤ, (i:ℚ)/w=a
    · obtain ⟨i,rfl⟩ := hit
      rw [coeff_embedZ]
      change _ = ((S:LaurentSeries ℂ).coeff i)
      cases i with
      | ofNat n => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast,LaurentSeries.coeff_coe_powerSeries] using series_coeff hw S n
      | negSucc n =>
        rw [PowerSeries.coeff_coe,ite_eq_left (Int.negSucc_lt_zero _),series_coeff_zero]
        intro k h
        have eqn := (div_left_inj₀ (by exact_mod_cast hw.ne' : (w:ℚ) ≠ 0)).mp h
        have nonneg : (0:ℚ) ≤ k := Nat.cast_nonneg _
        have neg : ((Int.negSucc n:ℤ):ℚ)<0 := by exact_mod_cast Int.negSucc_lt_zero n
        linarith
    · have off : ∀ i : ℤ, (i:ℚ)/w ≠ a := by simpa using hit
      rw [coeff_embedZ_off hw _ off,series_coeff_zero hw S a]
      intro n; simpa using off n
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) B
  rw [map_div₀,map_div₀,agrees,agrees]

theorem laurentAt_coeff_at {w : ℕ} (hw : 0<w) (B : LaurentSeries ℂ) (i : ℤ) :
    (laurentAt hw B).coeff (i/(w:ℚ)) = B.coeff i := by rw [laurentAt_eq_embedding,coeff_embedZ]

theorem laurentAt_coeff_off {w : ℕ} (hw : 0<w) (B : LaurentSeries ℂ) {q : ℚ}
    (off : ∀ i : ℤ, (i:ℚ)/w≠q) : (laurentAt hw B).coeff q=0 := by
  rw [laurentAt_eq_embedding]; exact coeff_embedZ_off hw B off

def integralCoeffs : Subring PuiseuxAmbient where
  carrier := {s | ∀ q, IsIntegral ℤ (s.coeff q)}
  zero_mem' q := by rw [HahnSeries.coeff_zero]; exact isIntegral_zero
  one_mem' q := by rw [HahnSeries.coeff_one]; split <;> first | exact isIntegral_one | exact isIntegral_zero
  add_mem' a b q := by rw [HahnSeries.coeff_add]; exact (a q).add (b q)
  neg_mem' a q := by rw [HahnSeries.coeff_neg]; exact (a q).neg
  mul_mem' a b q := by
    rw [HahnSeries.coeff_mul]
    exact (integralClosure ℤ ℂ).sum_mem (fun ij _ ↦ (a ij.1).mul (b ij.2))

private theorem integral_constant {c : ℂ} (h : IsIntegral ℤ c) :
    (HahnSeries.C c : PuiseuxAmbient) ∈ integralCoeffs := by
  intro q
  by_cases e : q=0
  · simpa only [e,HahnSeries.C_apply,HahnSeries.coeff_single_same] using h
  · rw [HahnSeries.C_apply,HahnSeries.coeff_single_of_ne e]; exact isIntegral_zero

def boundedCoeffs : Subring PuiseuxAmbient where
  carrier := {s | ∃ d : ℤ, d≠0 ∧ HahnSeries.C (d:ℂ)*s ∈ integralCoeffs}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  one_mem' := ⟨1,one_ne_zero,by simp⟩
  neg_mem' := fun ⟨d,hd,h⟩ ↦ ⟨d,hd,by simpa using integralCoeffs.neg_mem h⟩
  add_mem' {a b} := by
    rintro ⟨d,hd,h⟩ ⟨e,he,k⟩
    refine ⟨d*e,mul_ne_zero hd he,?_⟩
    have id : IsIntegral ℤ (d:ℂ) := isIntegral_algebraMap
    have ie : IsIntegral ℤ (e:ℂ) := isIntegral_algebraMap
    convert integralCoeffs.add_mem (integralCoeffs.mul_mem (integral_constant ie) h)
      (integralCoeffs.mul_mem (integral_constant id) k) using 1
    rw [Int.cast_mul,map_mul]; ring
  mul_mem' {a b} := by
    rintro ⟨d,hd,h⟩ ⟨e,he,k⟩
    refine ⟨d*e,mul_ne_zero hd he,?_⟩
    convert integralCoeffs.mul_mem h k using 1
    rw [Int.cast_mul,map_mul]; ring

theorem integral_orbit_branch {N : ℕ} (hn : 0<N) (c : GammaZeroCosets N) :
    laurentAt hn (OrbitReciprocity.expansion hn c) ∈ integralCoeffs := by
  let s := (split_nonempty N hn c.out⁻¹).some
  let u := RationalTranslation.phase s.k ^ s.t
  have un : u^s.k=1 := by
    dsimp only [u]
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,(RationalTranslation.phase_primitive s.kpos).pow_eq_one,one_zpow]
  have iu : IsIntegral ℤ u := IsIntegral.of_pow s.kpos (by rw [un]; exact isIntegral_one)
  have ii : IsIntegral ℤ u⁻¹ := IsIntegral.of_pow s.kpos (by rw [inv_pow,un,inv_one]; exact isIntegral_one)
  intro q
  rw [laurentAt_eq_embedding]
  by_cases h : ∃ i : ℤ, (i:ℚ)/N=q
  · obtain ⟨i,rfl⟩ := h
    rw [coeff_embedZ]
    change IsIntegral ℤ ((OrbitReciprocity.branch (s.a^2) _ u).coeff i)
    rw [OrbitReciprocity.branch_coeff]
    split_ifs
    · exact isIntegral_zero
    · exact ii.mul ((iu.pow _).mul (isIntegral_algebraMap (R:=ℤ) (A:=ℂ)))
    · exact isIntegral_zero
  · rw [coeff_embedZ_off hn _ (by simpa using h)]
    exact isIntegral_zero

theorem polynomial_orbit_bounded : Subring.closure orbitTowerGenerators ≤ boundedCoeffs := by
  apply Subring.closure_le.mpr
  rintro x (⟨a,rfl⟩|⟨N,c,rfl⟩)
  · have alg : IsAlgebraic ℤ (a:ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (mem_algebraicClosure_iff.mp a.property)
    obtain ⟨d,nd,h⟩ := alg.exists_integral_multiple
    refine ⟨d,nd,?_⟩
    rw [← map_mul]
    exact integral_constant (by simpa only [zsmul_eq_mul] using h)
  · exact ⟨1,one_ne_zero,by simpa using integral_orbit_branch N.property c⟩

end OggCES.CDT.WeakFields
