import OggCES.CDTWeakFourierRecognition
import OggCES.CDTMarkedTwoRational
import OggCES.CDTWeightZeroCriterion
import OggCES.CDTDegreeGrowth

/-! The even-width weak modular field and the principal congruence subfield
of the arithmetic Fourier tower, over the actual rational lambda field.
The finiteness, degree estimates and Shimura's boundedness for congruence
functions are hypotheses only in the final application to degree growth. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 UpperHalfPlane ModularForm Function TraceCongruence CongruenceFourier
  PowerSeries CongruenceSubgroup CDTLambdaCoordinate
open scoped Topology MatrixGroups Manifold

/-- The prime field with the actual width-two lambda Fourier series adjoined. -/
def base : Subfield PuiseuxAmbient := Subfield.closure {lambdaGenerator.value.val}

/-- Integral Laurent expansions at infinity, up to one positive integer
denominator. Holomorphy is required on the upper half-plane, meromorphy at
every cusp, and the common width divides n. The pole order at infinity and
the expansion width are allowed to vary. -/
def boundedGenerators (n : ℕ) : Set PuiseuxAmbient :=
  {x | ∃ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex ∧ cuspWidth Γ ∣ n ∧
    ∃ (w : SL(2,ℤ) → ℕ), (∀ g, 0 < w g) ∧ ∃ f ∈ weakForms Γ 0 w,
    ∃ (h d : ℕ+) (b : ℤ) (A : PowerSeries ℤ), (h:ℕ) ∣ n ∧
      (∀ z : ℍ, HasSum (fun k : ℕ ↦ (A.coeff k : ℂ)*Periodic.qParam (h:ℕ) z^k)
        ((d:ℕ)*Periodic.qParam (h:ℕ) z^(-b)*f z)) ∧
      x = (seriesAt h.property X)^b * seriesAt h.property (A.map (Int.castRingHom ℂ))/(d:ℕ)}

/-- R(2N) of CDT §4.2 presented in a common rational-exponent Fourier
ambient. The dummy index zero is assigned the base field. -/
def R (N : ℕ) : IntermediateField base PuiseuxAmbient :=
  if N=0 then ⊥ else IntermediateField.adjoin base (boundedGenerators (2*N))

def rationalCoefficients : Subfield PuiseuxAmbient :=
  ⨅ σ : ℂ ≃+* ℂ, (coefficientEquiv σ).toRingHom.eqLocusField (RingHom.id PuiseuxAmbient)

theorem lambda_in_congruence (N : ℕ) :
    base ≤ (slashFixed (Gamma (2*N))).map tower.subtype ⊓ rationalCoefficients := by
  apply Subfield.closure_le.mpr
  rintro x (rfl : x = _)
  constructor
  · refine ⟨lambdaGenerator.value,fun g hg ↦ ?_,rfl⟩
    exact (lambda_tower_fixed_iff g).2 (gamma_anti (dvd_mul_right 2 N) hg)
  · exact Subfield.mem_iInf.mpr fun σ ↦ lambda_series_fixed σ

/-- The principal-level modular functions in the arithmetic Fourier tower
with rational Fourier coefficients. -/
def M (N : ℕ) : IntermediateField base PuiseuxAmbient :=
  if N=0 then ⊥ else Subfield.extendScalars (lambda_in_congruence N)

theorem M_le_tower {N : ℕ} (pos : 0 < N) : (M N).toSubfield ≤ tower := by
  intro x hx
  rw [M,if_neg pos.ne'] at hx
  obtain ⟨y,_,rfl⟩ := hx.1
  exact y.property

theorem generators_mono {n m : ℕ} (dvd : n ∣ m) : boundedGenerators n ⊆ boundedGenerators m := by
  rintro x ⟨Γ,fi,wd,w,hw,f,hf,h,d,b,A,wh,ex,eqn⟩
  exact ⟨Γ,fi,dvd_trans wd dvd,w,hw,f,hf,h,d,b,A,dvd_trans wh dvd,ex,eqn⟩

theorem R_mono {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (dvd : n ∣ m) : R n ≤ R m := by
  rw [R,R,if_neg hn.ne',if_neg hm.ne']
  exact IntermediateField.adjoin.mono _ _ _ (generators_mono (Nat.mul_dvd_mul_left 2 dvd))

theorem M_mono {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (dvd : n ∣ m) : M n ≤ M m := by
  rw [M,M,if_neg hn.ne',if_neg hm.ne']
  rintro x ⟨⟨y,fix,rfl⟩,q⟩
  exact ⟨⟨y,fun g hg ↦ fix g (gamma_anti (Nat.mul_dvd_mul_left 2 dvd) hg),rfl⟩,q⟩

/-- Every integer-coefficient weak form of weight zero occurs as an actual
generator at an even level controlled by the cusp widths of its group. -/
theorem integral_mem_R (Γ : Subgroup SL(2,ℤ)) (fi : Γ.FiniteIndex) (w : SL(2,ℤ) → ℕ)
    (hw : ∀ g, 0 < w g) (f : ℍ → ℂ) (hf : f ∈ weakForms Γ 0 w) {h : ℕ} (hh : 0 < h)
    (a : ℕ → ℤ) (ex : Expansion h (fun n ↦ (a n : ℂ)) f) :
    seriesAt hh ((mk a).map (Int.castRingHom ℂ)) ∈ R (cuspWidth Γ * h) := by
  rw [R,if_neg (Nat.mul_pos (width_pos Γ) hh).ne']
  apply IntermediateField.subset_adjoin
  refine ⟨Γ,fi,dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _),w,hw,f,hf,⟨h,hh⟩,1,0,mk a,
    dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _),?_,?_⟩
  · intro z
    simp only [coeff_mk,PNat.val_ofNat,Nat.cast_one,neg_zero,zpow_zero,one_mul]
    convert ex z using 2
    rfl
  · simp

/-- Containment of the real weak fields in the congruence tower is already
enough for every weight and every finite-index group. -/
theorem integerCDT_of_tower (contained : ∀ N, 0 < N → (R N).toSubfield ≤ tower) : IntegerCDT := by
  apply integerCDT_iff_weight_zero.mpr
  intro Γ fi w hw f hf h hh a ex
  apply congruence_of_fourier_mem_tower hh ((mk a).map (Int.castRingHom ℂ)) hf.1
  · simpa only [coeff_map,coeff_mk,Int.coe_castRingHom] using ex
  · exact contained _ (Nat.mul_pos (width_pos Γ) hh) (integral_mem_R Γ fi w hw f hf hh a ex)

theorem integerCDT_of_field_equality (eqn : ∀ N, 0 < N → R N = M N) : IntegerCDT :=
  integerCDT_of_tower fun N pos ↦ eqn N pos ▸ M_le_tower pos

private abbrev intermediate_module {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) : Module K E := inferInstance

local instance (priority := 2000) rModule (n : ℕ) : Module base (R n) := intermediate_module (R n)
local instance (priority := 2000) mModule (n : ℕ) : Module base (M n) := intermediate_module (M n)

/-- The numerical degree-growth theorem applied to the actual modular fields. -/
theorem integerCDT_of_degree_growth (finite : ∀ N, FiniteDimensional base (R N)) (incl : ∀ N, M N ≤ R N)
    (double : ∀ N p, 0 < N → p.Prime → ¬p ∣ 2*N → M N ≠ R N →
      2*(Module.finrank base (R N)/Module.finrank base (M N)) ≤
        Module.finrank base (R (N*p))/Module.finrank base (M (N*p)))
    (upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      (Module.finrank base (R N) : ℝ) ≤ C*(1+Real.log N)*(Module.finrank base (M N):ℝ)) :
    IntegerCDT := by
  let := finite
  exact integerCDT_of_field_equality fun _ hn ↦ (field_equality_of_degree_growth M R incl double upper hn).symm
end OggCES.CDT.WeakFields
