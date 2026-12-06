import OggCES.GammaZeroCyclotomicCusps
import OggCES.GammaZeroSquarefreeCuspidalClasses
import OggCES.CuspidalDivisorAverage

/-! # A uniform cyclotomic bound on descent of cuspidal divisor classes -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "G" => arithmeticGalois (modularFunctionFieldFull N)
local notation "χ" => OggCES.J1.Cuspidal.cuspDeterminant N

private theorem fixed_j (σ : Gal(C/ℚ)) : G σ • CharPModel.jBar N = CharPModel.jBar N := by
  apply Subtype.ext
  rw [coe_arithmeticGalois_smul, jBar_series]
  exact map_jqModC (σ : C →+* C)

/-- A rational point represented by a geometric cuspidal divisor has a
Galois-invariant cuspidal representative after multiplication by φ(N). -/
theorem totient_nsmul_mem_rationalClasses (x : rationalPoints N) (geom : x ∈ geometricClasses N) :
    N.totient • x ∈ rationalClasses N := by
  obtain ⟨D, hd, repr⟩ := geom
  change Pic0.mk D = x.val at repr
  obtain ⟨B, support, invariant, rep⟩ := OggCES.exists_invariant_cuspidal_multiple
    (CharPModel.jBar N) G χ (OggCES.J1.Cuspidal.cuspDeterminant_surjective N) (fixed_j N)
    (fun same v pole => OggCES.J1.Forgetful.pole_action_eq_of_determinant_eq N same v pole) D hd
    (fun σ => by rw [repr]; exact x.property σ)
  refine ⟨B, ⟨support, invariant⟩, ?_⟩
  change Pic0.mk B = N.totient • x.val
  simpa only [ZMod.card_units_eq_totient, repr] using rep

end ModularCurve.Cuspidal

namespace OggCES.J0.UpstreamModular
open ModularCurve
variable (N : ℕ) [NeZero N]

theorem geometricCuspidalPoints_eq_geometricClasses : geometricCuspidalPoints N = Cuspidal.geometricClasses N := by
  have matchJ : CharPModel.jBar N = geometricJ N :=
    Subtype.ext ((Cuspidal.jBar_series N).trans (geometricJ_series N).symm)
  change (poleClasses (k := AlgebraicClosure ℚ) (geometricJ N)).comap _ = _
  rw [← matchJ]
  rfl

/-- Euler's totient annihilates the difference between rational points of
the geometric cuspidal group and classes of rational cuspidal divisors. -/
theorem totient_nsmul_mem_rationalCuspidalPoints (x : rationalJZero N) (hx : x ∈ geometricCuspidalPoints N) :
    N.totient • x ∈ rationalCuspidalPoints N := by
  rw [geometricCuspidalPoints_eq_geometricClasses] at hx
  exact (mem_rationalCuspidalPoints_iff_invariant_representative N _).mpr
    (Cuspidal.totient_nsmul_mem_rationalClasses N x hx)

end OggCES.J0.UpstreamModular
