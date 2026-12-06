import OggCES.CDTPrincipalBoundedField
import OggCES.CDTWeakFieldClearing
import OggCES.IntegralFourier

/-! # Rational Fourier functions in the tower as fractions of integral power series -/

noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CDTLambdaCoordinate CongruenceFourier IntegralFourier PowerSeries

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

/-- Integral Fourier fractions in the coordinate of width w. -/
def integerFractionAt {w : ℕ} (hw : 0 < w) : K →+* PuiseuxAmbient :=
  (embedAt hw).comp (specialize ℂ)

theorem integerFractionAt_series {w : ℕ} (hw : 0 < w) (A : PowerSeries ℤ) :
    integerFractionAt hw (algebraMap _ K A) = seriesEmbedding hw A := by
  simp [integerFractionAt, seriesEmbedding]

/-- One common width suffices for every element of the bounded weak modular field. -/
theorem weak_integral_fractions {N : ℕ} (hn : 0 < N) :
    (R N).toSubfield ≤ (integerFractionAt (Nat.mul_pos (by decide : 0 < 2) hn)).fieldRange := by
  let pos := Nat.mul_pos (by decide : 0 < 2) hn
  let F := (integerFractionAt pos).fieldRange
  have series (A : PowerSeries ℤ) : seriesEmbedding pos A ∈ F :=
    ⟨algebraMap _ K A, integerFractionAt_series pos A⟩
  have natmem (m : ℕ) : (m : PuiseuxAmbient) ∈ F := ⟨(m : K), map_natCast _ _⟩
  have coord : coordinateValue ∈ F := (coordinate_at_width hn) ▸ series _
  have nc : coordinateValue ≠ 0 := by
    rw [← parameter_X]
    exact (map_ne_zero base.subtype).2 ((map_ne_zero parameterEquiv).2 RatFunc.X_ne_zero)
  have inc : base ≤ F := by
    apply Subfield.closure_le.mpr
    rintro y (rfl : y = _)
    have e : lambdaGenerator.value.val = 16 * coordinateValue := by
      change lambdaGenerator.value.val = 16 * (lambdaGenerator.value.val/16)
      ring
    rw [e]
    exact F.mul_mem (natmem 16) coord
  let E := Subfield.extendScalars inc
  have all : R N ≤ E := by
    rw [R, if_neg hn.ne']
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨d, k, A, eqn⟩ := integral_after_coordinate_power hn hx
    let t : PuiseuxAmbient := (d:ℕ)*coordinateValue^k
    have mem : t*x ∈ F := eqn ▸ series A
    have tm : t ∈ F := F.mul_mem (natmem _) (F.pow_mem coord k)
    have nz : t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr d.property.ne') (pow_ne_zero _ nc)
    exact (show x ∈ F by simpa only [mul_div_cancel_left₀ _ nz] using F.div_mem mem tm)
  exact all

/-- Any congruence tower element with rational coefficients admits a presentation
as a quotient of integral power series at a single positive width. -/
theorem rational_tower_integral_fraction (x : tower)
    (rat : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val = x.val) :
    ∃ w : ℕ+, ∃ a : K, integerFractionAt w.property a = x.val := by
  obtain ⟨n, hn⟩ := exists_principal_fixed x
  have mem : x.val ∈ M n.val := by
    unfold M
    split
    next hz => exact (n.property.ne' hz).elim
    next => exact ⟨⟨x, fun g hg ↦ hn g (TraceCongruence.gamma_anti (dvd_mul_left n.val 2) hg), rfl⟩,
      Subfield.mem_iInf.mpr rat⟩
  obtain ⟨a, eqn⟩ := weak_integral_fractions n.property (principal_le_weak n.val mem)
  exact ⟨⟨2*n.val, Nat.mul_pos (by decide) n.property⟩, a, eqn⟩

end OggCES.CDT.WeakFields

