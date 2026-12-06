import OggCES.LineDivisorCoordinates
import OggCES.GeometricDivisorLineClass

/-! # Divisor coordinates of the line representing the prescribed Jacobian point -/

noncomputable section
open AlgebraicCurve AlgebraicGeometry CategoryTheory
namespace ModularCurve.JZeroNeronObjectAtP.LevelModel
variable {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N

/-- The geometric fibre of any integral line representing the divisor d
has meromorphic coordinates whose divisor represents [d]. The same
coordinates compute the orders of its actual regular frames. -/
theorem exists_frameCoordinates_of_divisorLine_iso (M : LevelModel N p A)
    (L : M.geometricFibreModel.C.Modules) (hL : Scheme.Modules.IsInvertible L) (d : Divisor Qbar Fbar)
    (iso : Nonempty (L ≅ M.geometricDivisorLine d)) :
    ∃ c : M.geometricFibreModel.FrameCoordinates L,
      (QuotientAddGroup.mk c.divisor : Pic Qbar Fbar) = QuotientAddGroup.mk d := by
  have := isCurveOver_modularFunctionFieldBar N
  obtain ⟨cl,eqIso,tensor,unit,points,coords⟩ := M.geometricFibreModel.exists_classMap_frameCoordinates
  obtain ⟨c,hc⟩ := coords L hL
  exact ⟨c,hc.symm.trans ((eqIso _ _ hL iso).trans (M.classMap_geometricDivisorLine cl tensor unit points d).2)⟩

end ModularCurve.JZeroNeronObjectAtP.LevelModel
