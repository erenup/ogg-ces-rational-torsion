import OggCES.SupportedRationalFiber

/-! For every prime supported by the pattern, the lower-coordinate
Kummer class has a representative in the genuine rational Fourier
field of level M. No auxiliary arithmetic or geometric cover is assumed. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup
open scoped MatrixGroups
set_option maxHeartbeats 1000000

theorem lower_rational_factor_of_supported_of_criteria {M ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hm : 0 < M) (hr : r.Prime) (large : 5 ≤ ℓ) (a : IntegralFourier.jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr.pos hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (PadicDisc.fourierUnit ℓ a nz)) m = 0) :
    ∃ (v : IntegralFourier.jField M) (y : tower),
      towerDivide hr.pos (rationalFixedEmbedding (r*M) a).val = (rationalFixedEmbedding M v).val * y^ℓ := by
  classical
  let t := towerDivide hr.pos (rationalFixedEmbedding (r*M) a).val
  let hp : ℓ.Prime := Fact.out
  have nt : t ≠ 0 := by
    intro e
    apply nz
    have h := (map_eq_zero (towerDivide hr.pos)).mp e
    have eqn : rationalFixedEmbedding (r*M) a = 0 := Subtype.ext h
    exact congrArg Subtype.val ((map_eq_zero _).mp eqn)
  obtain ⟨S₀,x,b,et,hx,hb,pow,fx,arith⟩ := supported_finite_equation_of_criteria crit hm hr.pos
    (hp.odd_of_ne_two (by omega)) a nz divisor supported
  have nx : x ≠ 0 := fun e ↦ nt (et.symm.trans (e ▸ map_zero _))
  have nb : b ≠ 0 := by
    intro e
    rw [e,zero_pow hp.ne_zero] at pow
    exact (div_ne_zero ((map_ne_zero _).mpr nx) nx) pow.symm
  obtain ⟨m,div,level₀⟩ := S₀.common_level ⟨M*ℓ,Nat.mul_pos hm hp.pos⟩
  have dM : M ∣ (m:ℕ) := (dvd_mul_right M ℓ).trans div
  have dl : ℓ ∣ (m:ℕ) := (dvd_mul_left ℓ M).trans div
  obtain ⟨w,ew⟩ := IsAlgClosed.exists_pow_nat_eq ((orbitLead x):ℂ) hp.pos
  have aw : IsAlgebraic ℚ w := IsAlgebraic.of_pow hp.pos (ew ▸ mem_algebraicClosure_iff.mp (orbitLead x).property)
  let c : algebraicConstants := ⟨w,mem_algebraicClosure_iff.mpr aw⟩
  have ec : c^ℓ = orbitLead x := Subtype.ext ew
  obtain ⟨S,C,sub,level,has,constants,coeffs⟩ := S₀.constant_saturation m level₀ {algebraicPhase m,c}
  let x₀ : S.field := ⟨x,Subfield.subset_closure (sub hx)⟩
  let b₀ : S.field := ⟨b,Subfield.subset_closure (sub hb)⟩
  let X := Units.mk0 x₀ (fun e ↦ nx (congrArg Subtype.val e))
  let B := Units.mk0 b₀ (fun e ↦ nb (congrArg Subtype.val e))
  have eqn : Units.map (S.fullGeo ModularGroup.T).toMonoidHom X = X*B^ℓ := by
    apply Units.ext; apply Subtype.ext
    change orbitGeometric ModularGroup.T x = x*b^ℓ
    rw [pow,mul_div_cancel₀ _ nx]
  have inside (z : S.field) : orbitConstant (orbitLead z.val) ∈ S.field :=
    constants ⟨_,coeffs z z.val.val.order⟩
  have phase := constants ⟨algebraicPhase m,has _ (by simp)⟩
  let l : S.field := ⟨orbitConstant c,constants ⟨c,has c (by simp)⟩⟩
  have fixed : l ∈ S.E M := (S.mem_E_iff M _).2 (fun g _ ↦ by
    have e := congrArg orbitIntoTower (orbitGeometric_constant g⁻¹ c)
    rw [orbitGeometric_inclusion] at e
    simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using e)
  let v : S.E M := ⟨l,fixed⟩
  have vn : v ≠ 0 := by
    intro e
    have nc : c = 0 := (map_eq_zero orbitConstantHom).mp (congrArg (fun a : S.E M ↦ a.val.val) e)
    exact orbitLead_ne nx (by rw [← ec,nc,zero_pow hp.ne_zero])
  have leading : S.leadL M inside X = (Units.mk0 v vn)^ℓ := by
    apply Units.ext; apply Subtype.ext; apply Subtype.ext
    change orbitConstant (orbitLead x) = (orbitConstant c)^ℓ
    rw [← ec]; exact map_pow orbitConstantHom _ _
  obtain ⟨k,y,he⟩ := S.rational_fiber hm hp large hr m dM dl phase level inside X fx arith
    ⟨B,eqn⟩ ⟨_,leading⟩
  obtain ⟨v,hv⟩ := (S.mem_K_iff hm k.val.val).1 k.val.property
  refine ⟨v,orbitIntoTower y.val.val,?_⟩
  rw [← et,hv]
  have e := congrArg (fun q : S.fieldˣ ↦ orbitIntoTower q.val.val) he
  change orbitIntoTower x = orbitIntoTower (k.val.val.val.val*y.val.val^ℓ) at e
  simpa only [map_mul,map_pow] using e

theorem lower_rational_factor_of_supported (cdt : TraceCongruence.IntegerCDT) {M ℓ r : ℕ} [Fact ℓ.Prime]
    (hm : 0 < M) (hr : r.Prime) (large : 5 ≤ ℓ) (a : IntegralFourier.jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr.pos hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (PadicDisc.fourierUnit ℓ a nz)) m = 0) :
    ∃ (v : IntegralFourier.jField M) (y : tower),
      towerDivide hr.pos (rationalFixedEmbedding (r*M) a).val = (rationalFixedEmbedding M v).val * y^ℓ :=
  lower_rational_factor_of_supported_of_criteria (.ofIntegerCDT ℓ cdt) hm hr large a nz divisor supported

end OggCES.J0.CongruenceFourier
