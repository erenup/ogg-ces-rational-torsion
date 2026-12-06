module
public import OggCES.TowerRationalGerms

/-! The ordinary modular radical has the specified rational Fourier
element as its exact power in the arithmetic congruence tower. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.PadicDisc
open Filter Function UpperHalfPlane CongruenceFourier TraceCongruence ComplexFourier
open scoped Topology

/-- The power of any tower representative of the given analytic radical
is the rational element itself; the normalized Fourier leading coefficient
requires no scalar correction. A single interior germ detects equality. -/
theorem CuspRoot.exact_power {N n : ℕ} (hn : 0 < N) (a : IntegralFourier.jField N)
    {F : ℂ → ℂ} (R : CuspRoot n F) (z : ℍ) (mF : MeromorphicAt F (z:ℂ))
    (atPoint : rationalRealization hn z (FourierDivisor.function hn.ne' a) = DiscCenter.germOf (z:ℂ) F mF)
    (modular : IsCongruenceMeromorphicFunction (fun v : ℍ ↦ R.root v)) (x : Laurent)
    (rep : Represents R.width (fun v : ℍ ↦ R.root v) x) :
    let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,_,modular,x,rep⟩
    i.value^n = (rationalFixedEmbedding N a).val := by
  dsimp only
  let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,_,modular,x,rep⟩
  change i.value^n = _
  apply (interiorGerm z).injective
  rw [map_pow,interiorGerm_generator,interiorGerm_rational hn z]
  rw [show FourierDivisor.functionHom hn.ne' a = FourierDivisor.function hn.ne' a from rfl,atPoint]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [R.power z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t e ht
  change R.root ((ofComplex t : ℍ):ℂ)^n = F t
  simpa only [ofComplex_apply_of_im_pos ht,Pi.pow_apply] using e

/-- Integer CDT applied to the ordinary analytic root gives an actual
root of the embedded arithmetic Fourier element in the congruence tower. -/
theorem ordinary_tower_root_of_criteria {N ℓ : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hn : 0 < N) (a : IntegralFourier.jField N) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' a ℓ)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) = 0) :
    ∃ y : tower, y^ℓ = (rationalFixedEmbedding N a).val := by
  obtain ⟨F,mF,atPoint,_,R,T,ordinary,_⟩ := plane_field_equations_of_criteria crit hn one_pos a nz divisor
  obtain ⟨modular,x,_,rep,_,_⟩ := ordinary zero
  let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,_,modular,x.val,rep⟩
  let z : ℍ := ⟨Complex.I,by simp⟩
  exact ⟨i.value,R.exact_power hn a z (mF _ z.im_pos) (atPoint z) modular x.val rep⟩

theorem ordinary_tower_root_of_integerCDT (cdt : IntegerCDT) {N ℓ : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (a : IntegralFourier.jField N) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' a ℓ)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) = 0) :
    ∃ y : tower, y^ℓ = (rationalFixedEmbedding N a).val :=
  ordinary_tower_root_of_criteria (.ofIntegerCDT ℓ cdt) hn a nz divisor zero

end OggCES.J0.PadicDisc
