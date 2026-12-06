import OggCES.OddSquareEtaUnit
import Theorems.Thm_ModularCurve_sharpUnitInvariant

/-! # The rational sharp eta unit and its width-one Fourier data -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open ModularCurve ModularForm UpperHalfPlane CongruenceSubgroup IntegralFourier
  FourierDivisor CubicDescent PadicDisc

/-- The sharp eta quotient at level t, pulled to any multiple N, is a
rational modular unit. Its width-one order is minus the Eisenstein numerator
and its normalized binary Euler exponents vanish. -/
theorem rational_sharp_eta_unit {N t : ℕ} (np : 0<N) (level : t∣N) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (sharpUnitFun t) ∧
      openDivisor np.ne' f=0 ∧ cuspOrder f= -(eisensteinNumerator t:ℤ) ∧
      rationalFourierPattern 2 N f = 0 := by
  have tp := Nat.pos_of_dvd_of_pos level np
  let : NeZero t := ⟨tp.ne'⟩
  have expdvd : sharpExp t∣24 := ⟨_,(sharpExp_mul_sharpIndex t).symm⟩
  have shape (z : ℍ) : sharpUnitFun t z=etaRatio t z^sharpExp t := by
    rw [sharpUnitFun_apply,coe_heckeDiagMatrix_smul tp.ne']
    rfl
  have fixed (g) (hg : g∈Gamma0 t) (z : ℍ) :
      etaRatio t (g • z)^sharpExp t = etaRatio t z^sharpExp t := by
    simpa only [← shape] using sharpUnitInvariant t g hg z
  have mul : (sharpExp t:ℤ)*((t:ℤ)-1)=24*(eisensteinNumerator t:ℤ) := by
    simpa only [Nat.cast_mul,Nat.cast_sub tp,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ℤ) (sharpExp_mul_sub_one t)
  have weight : (1-(t:ℤ))*(sharpExp t:ℤ)=24 * -(eisensteinNumerator t:ℤ) := by
    linear_combination -mul
  obtain ⟨f,rep,unit,ord,pattern⟩ := lift_eta_pair np level expdvd _ weight fixed
  refine ⟨f,(funext shape).symm ▸ rep,unit,ord,?_⟩
  have even := (ZMod.natCast_eq_zero_iff (sharpExp t) 2).mpr (two_dvd_sharpExp t)
  funext n
  rw [pattern]
  simp [even]

end OggCES.J0.DyadicCharacter

