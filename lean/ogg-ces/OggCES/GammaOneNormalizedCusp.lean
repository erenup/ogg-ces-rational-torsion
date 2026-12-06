import OggCES.GammaOneWidthOneCusp
import OggCES.GammaOneMeromorphicRoots
import OggCES.CuspRadicalAtWidth

/-! # The analytic branches at infinity of an arithmetic X₁ function and its translate -/

noncomputable section

namespace OggCES.J1.Fourier

open ModularCurve OggCES.J0 CongruenceFourier PadicDisc Filter Function UpperHalfPlane PowerSeries
open scoped Topology

/-- The width-one parameter and its normalized unit, chosen for the same tower value. -/
structure CuspModel (a : tower) (G : PowerSeries ℚ) where
  generator : TowerGenerator
  value : generator.value = a
  Y : ℂ → ℂ
  mer : MeromorphicAt Y 0
  parameter : ∀ z : ℍ, generator.f z = Y (Periodic.qParam 1 z)
  b : ℤ
  c : ℚ
  nc : c ≠ 0
  U : ℂ → ℂ
  analytic : AnalyticAt ℂ U 0
  normalized : U 0 = 1
  taylor : taylorAtZero U = map (Rat.castHom ℂ) G
  expansion : Y =ᶠ[𝓝[≠] (0:ℂ)] fun q ↦ q^b * (c:ℂ) * U q

theorem normalized_cusp_model (N : ℕ) [NeZero N] (f : (x1FunctionField N)ˣ)
    {G : PowerSeries ℚ} (hG : RationalExpansion (fraction N f.val) G) :
    Nonempty (CuspModel (towerEmbedding N f.val).val G) := by
  obtain ⟨i,Y,eqn,mer,par,ev⟩ := width_one_model N f.val
  obtain ⟨b,c,U,nc,hu,u₀,tay,exp⟩ := hG.of_cusp_evaluation ((map_ne_zero _).mpr f.ne_zero) mer ev
  exact ⟨⟨i,eqn,Y,mer,par,b,c,nc,U,hu,u₀,tay,exp⟩⟩

variable {a : tower} {G : PowerSeries ℚ} (M : CuspModel a G)

theorem CuspModel.interior_agree (z : ℍ) :
    (towerRepresentative a).f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] M.generator.f ∘ ofComplex :=
  Germ.coe_eq.mp (congrArg Subtype.val ((congrArg (interiorGerm z) M.value.symm).trans
    (interiorGerm_generator z M.generator)))

theorem CuspModel.translation_agree {r : ℕ} (hr : 0 < r) (nz : a ≠ 0) (z : ℍ) :
    (towerRepresentative (rationalShift hr a / a)).f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)]
      (RationalTranslation.translate r M.generator.f / M.generator.f) ∘ ofComplex := by
  let i := M.generator
  let j := i.rationalTranslate hr
  have ij : j.value = rationalShift hr a := (rationalShift_generator hr i).symm.trans (congrArg _ M.value)
  have products := congrArg (interiorGerm z) (div_mul_cancel₀ (rationalShift hr a) nz)
  rw [map_mul, ← M.value, interiorGerm_generator z i, ← M.value.symm, ← ij, interiorGerm_generator] at products
  have relation := Germ.coe_eq.mp (congrArg Subtype.val products)
  have nonzero : ∀ᶠ t in 𝓝[≠] (z:ℂ), (i.f ∘ ofComplex) t ≠ 0 := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (i.modular.2.1 z)).mp
    intro h
    apply (map_ne_zero (interiorGerm z)).mpr nz
    rw [← M.value, interiorGerm_generator]
    exact Subtype.ext (Germ.coe_eq.mpr (meromorphicOrderAt_eq_top_iff.mp h))
  filter_upwards [relation, nonzero] with t e ne
  rw [ij] at e
  exact (eq_div_iff ne).mpr e

theorem CuspModel.ordinary_power {n : ℕ} (R : CuspRoot n ((towerRepresentative a).f ∘ ofComplex)) :
    R.germ^n =ᶠ[𝓝[≠] (0:ℂ)] fun q ↦ q^((R.width:ℤ)*M.b) * (M.c:ℂ) * M.U (q^R.width) :=
  R.power_at_normalized_unit M.mer M.parameter M.interior_agree M.b M.c M.expansion

/-- At the actual width of the translated radical the Laurent order of its n-th power
is zero, the leading term is the phase to the original order, and its unit is the
quotient of the translated and ordinary normalized units. -/
theorem CuspModel.translated_power {r n : ℕ} (hr : 0 < r) (nz : a ≠ 0)
    (R : CuspRoot n ((towerRepresentative (rationalShift hr a / a)).f ∘ ofComplex)) :
    let ζ := RationalTranslation.phase r
    R.germ^n =ᶠ[𝓝[≠] (0:ℂ)] fun q ↦ ζ^M.b * (M.U (ζ*q^R.width) / M.U (q^R.width)) := by
  let ζ := RationalTranslation.phase r
  have nζ : ζ ≠ 0 := (RationalTranslation.phase_primitive hr).ne_zero hr.ne'
  let Z := fun q ↦ M.Y (ζ*q) / M.Y q
  have at0 : MeromorphicAt M.Y (ζ * 0) := by simpa only [mul_zero] using M.mer
  have mz : MeromorphicAt Z 0 :=
    (at0.comp_analyticAt (g := fun q : ℂ ↦ ζ*q) (by fun_prop)).div M.mer
  have pv (z : ℍ) : (RationalTranslation.translate r M.generator.f / M.generator.f) z =
      Z (Periodic.qParam 1 z) := by
    simp only [Z, Pi.div_apply, RationalTranslation.translate, M.parameter]
    congr 2
    simp only [ζ, RationalTranslation.phase, UpperHalfPlane.coe_vadd, Periodic.qParam, Complex.ofReal_one,
      div_one, mul_add, Complex.exp_add]
  have unit : Z =ᶠ[𝓝[≠] (0:ℂ)] fun q ↦ q^(0:ℤ) * ζ^M.b * (M.U (ζ*q) / M.U q) := by
    filter_upwards [M.expansion,(phase_punctured nζ).eventually M.expansion,self_mem_nhdsWithin] with q h h' nq
    have k : q^M.b * (M.c:ℂ) ≠ 0 := mul_ne_zero (zpow_ne_zero _ nq) (Rat.cast_ne_zero.mpr M.nc)
    change M.Y (ζ*q) / M.Y q = _
    rw [h',h,mul_zpow,zpow_zero,one_mul]
    rw [show ζ^M.b*q^M.b*(M.c:ℂ)*M.U (ζ*q) = (q^M.b*(M.c:ℂ))*(ζ^M.b*M.U (ζ*q)) by ring,
      mul_div_mul_left _ _ k, mul_div_assoc]
  simpa only [Int.mul_zero,zpow_zero,one_mul] using R.power_at_normalized_unit mz pv
    (M.translation_agree hr nz) 0 (ζ^M.b) unit

end OggCES.J1.Fourier

