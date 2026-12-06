import OggCES.RationalTowerShift

/-! The root of the translated quotient in the tower has the quotient of
the explicit Hahn translate and the original Fourier element as its power. -/

section
noncomputable section
namespace OggCES.J0.PadicDisc
open Filter Function UpperHalfPlane CongruenceFourier TraceCongruence ComplexFourier
open scoped Topology

private theorem shift_punctured (u : ℝ) (z : ℂ) :
    Tendsto (fun v : ℂ ↦ v+(u:ℂ)) (𝓝[≠] z) (𝓝[≠] (z+u)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuousAt_id.add_const (u:ℂ)).continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with v nv
  exact fun e ↦ nv (add_right_cancel e)

theorem CuspRoot.translated_exact_power {N n r : ℕ} (hn : 0 < N) (hr : 0 < r)
    (a : IntegralFourier.jField N) (na : a.val ≠ 0) {F : ℂ → ℂ}
    (R : CuspRoot n (LargePrime.quotientOfTranslate r F)) (z : ℍ)
    (mF : MeromorphicOn F {q | 0 < q.im})
    (atPoint : ∀ v : ℍ, rationalRealization hn v (FourierDivisor.function hn.ne' a) =
      DiscCenter.germOf (v:ℂ) F (mF _ v.im_pos))
    (modular : IsCongruenceMeromorphicFunction (fun v : ℍ ↦ R.root v)) (x : Laurent)
    (rep : Represents R.width (fun v : ℍ ↦ R.root v) x) :
    let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,_,modular,x,rep⟩
    i.value^n = rationalShift hr (rationalFixedEmbedding N a).val / (rationalFixedEmbedding N a).val := by
  dsimp only
  let E := (rationalFixedEmbedding N a).val
  let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,_,modular,x,rep⟩
  let j := towerRepresentative E
  have jE : j.value = E := representative_value E
  have nonzero : E ≠ 0 := by
    intro h
    apply na
    have h' : rationalFixedEmbedding N a = 0 := Subtype.ext h
    exact congrArg Subtype.val ((map_eq_zero (rationalFixedEmbedding N)).mp h')
  change i.value^n = rationalShift hr E / E
  apply (eq_div_iff nonzero).2
  apply (interiorGerm z).injective
  rw [map_mul,map_pow,← jE,rationalShift_generator,interiorGerm_generator,interiorGerm_generator,interiorGerm_generator]
  have eqF (v : ℍ) : (j.f ∘ ofComplex) =ᶠ[𝓝[≠] (v:ℂ)] F := by
    have h := (interiorGerm_generator v j).symm.trans
      ((congrArg (interiorGerm v) jE).trans ((interiorGerm_rational hn v a).trans (atPoint v)))
    exact Germ.coe_eq.mp (congrArg Subtype.val h)
  have Fnz : meromorphicOrderAt F (z:ℂ) ≠ ⊤ := by
    intro h
    apply nonzero
    apply (map_eq_zero (interiorGerm z)).mp
    rw [← jE,interiorGerm_generator]
    apply Subtype.ext
    exact Germ.coe_eq.mpr ((eqF z).trans (meromorphicOrderAt_eq_top_iff.mp h))
  have invF : F * F⁻¹ =ᶠ[𝓝[≠] (z : ℂ)] 1 := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mF _ z.im_pos)).mp Fnz] with t ht
    exact mul_inv_cancel₀ ht
  let u : ℝ := (r:ℝ)⁻¹
  have shifted : (j.f ∘ ofComplex) =ᶠ[𝓝[≠] ((z:ℂ)+u)] F := by
    simpa only [coe_vadd,add_comm] using eqF (u +ᵥ z)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [R.power z,eqF z,(shift_punctured u z).eventually shifted,invF,
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t e ej es ein ht
  have ht' : 0 < (t+(u:ℂ)).im := by simpa using ht
  have tr : u +ᵥ ofComplex t = ofComplex (t+u) := by
    apply UpperHalfPlane.ext
    simp [coe_vadd,ofComplex_apply_of_im_pos ht,ofComplex_apply_of_im_pos ht',add_comm]
  change R.root ((ofComplex t : ℍ):ℂ)^n * j.f (ofComplex t) = j.f (u +ᵥ ofComplex t)
  change R.root t^n = F (t+(r:ℂ)⁻¹) / F t at e
  change F t * (F t)⁻¹ = 1 at ein
  change j.f (ofComplex t) = F t at ej
  change j.f (ofComplex (t+u)) = F (t+u) at es
  rw [ej,tr,es,ofComplex_apply_of_im_pos ht,e]
  change _ = F (t+(((r:ℝ)⁻¹:ℝ):ℂ))
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_assoc,mul_comm ((F t)⁻¹),ein,mul_one]

/-- Every supported bad-prime pattern gives an actual Kummer equation for
the rational shift of the specified arithmetic Fourier element. -/
theorem translated_tower_root_of_criteria {N ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hn : 0 < N) (hr : 0 < r) (a : IntegralFourier.jField N) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) m = 0) :
    ∃ y : tower, y^ℓ = rationalShift hr (rationalFixedEmbedding N a).val / (rationalFixedEmbedding N a).val := by
  obtain ⟨F,mF,atPoint,_,_,T,_,translated⟩ := plane_field_equations_of_criteria crit hn hr a nz divisor
  obtain ⟨modular,x,_,rep,_,_⟩ := translated supported
  let i : TowerGenerator := ⟨⟨T.width,T.width_pos⟩,_,modular,x.val,rep⟩
  let z : ℍ := ⟨Complex.I,by simp⟩
  exact ⟨i.value,T.translated_exact_power hn hr a nz z mF atPoint modular x.val rep⟩

theorem translated_tower_root_of_integerCDT (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : 0 < r) (a : IntegralFourier.jField N) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) m = 0) :
    ∃ y : tower, y^ℓ = rationalShift hr (rationalFixedEmbedding N a).val / (rationalFixedEmbedding N a).val :=
  translated_tower_root_of_criteria (.ofIntegerCDT ℓ cdt) hn hr a nz divisor supported

end OggCES.J0.PadicDisc
