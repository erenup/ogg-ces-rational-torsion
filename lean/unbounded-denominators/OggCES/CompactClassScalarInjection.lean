module
public import OggCES.CompactPointPullback

/-! Extension to algebraically closed constants is injective on genuine
Weil divisor classes of the compact normalized Fourier curve. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry GlobalTate NormalizedCharts CompactWeil FourierGalois
variable (N : ℕ) (hn : N ≠ 0)
local notation "C" => model ℚ N hn
local notation "Y" => model Constants N hn
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "π" => pullback Constants N hn

theorem fourierRange (k : Type) [Field k] [CharZero k] :
    (fourierPrincipal k N hn).range = (principal k N hn).range := by
  ext d
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨u,rfl⟩
    let e := (Units.mapEquiv (modelFunctionField k N hn).symm.toMulEquiv).toAdditive
    obtain ⟨b,rfl⟩ := e.surjective u
    exact ⟨b,rfl⟩

/-- A rational Weil divisor becomes principal over the algebraic closure
if and only if it is the intrinsic divisor of a rational function. -/
theorem pullback_principal_iff (d : Weil C) :
    π d ∈ (principal Constants N hn).range ↔ d ∈ (principal ℚ N hn).range := by
  rw [← fourierRange N hn Constants,← fourierRange N hn ℚ]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,_⟩ := rational_generator N hn f.toMul ((extends_iff_pullback_eq N hn d _).mpr hf.symm)
    exact ⟨Additive.ofMul g,hg⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,((extends_iff_pullback_eq N hn _ _).mp (extends_principal N hn g.toMul)).symm⟩

/-- Extension of scalars on the compact Weil divisor class groups. -/
def classPullback : classGroup ℚ N hn →+ classGroup Constants N hn :=
  QuotientAddGroup.map _ _ π (fun d hd ↦ (pullback_principal_iff N hn d).mpr hd)

@[simp] theorem classPullback_mk (d : Weil C) :
    classPullback N hn (QuotientAddGroup.mk' (principal ℚ N hn).range d) =
      QuotientAddGroup.mk' (principal Constants N hn).range (π d) := rfl

theorem classPullback_injective : Function.Injective (classPullback N hn) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro c hc
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (principal ℚ N hn).range c
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply (pullback_principal_iff N hn d).mp
  exact (QuotientAddGroup.eq_zero_iff _).mp (AddMonoidHom.mem_ker.mp hc)

/-- Consequence on the actual compact degree-zero subgroup over the
rationals. Every rational degree-zero class has a distinct image. -/
theorem degreeZero_injective :
    Function.Injective ((classPullback N hn).comp (degreeZeroClasses ℚ N hn).subtype) :=
  (classPullback_injective N hn).comp Subtype.val_injective

end OggCES.J0.CompactChart
