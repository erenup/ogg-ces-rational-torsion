import OggCES.DyadicDilationSquareDescent
import OggCES.DyadicEtaTwistSlash
import OggCES.DyadicEtaTowerOrders
import OggCES.CubicRationalFactors

/-! # The dilation factorization for a rational function times an eta twist -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CongruenceFourier CongruenceSubgroup CubicCharacter DyadicCharacter IntegralFourier

/-- For the paper's actual twisted function on X₀(rM), its quartic eta
multiplier supplies the eigencharacter input to geometric descent. -/
theorem eta_twist_dilation_of_translation_square {r M : ℕ} [hp : Fact r.Prime] (odd : Odd r)
    (hM : 0<M) (oddM : Odd M) (cop : r.Coprime M) (f : Functions (r*M))
    (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d=0) :
    let a := fieldEmbedding (r*M) f.toMul.val*(twistGenerator (Nat.mul_pos hp.out.pos hM) (odd.mul oddM) c w).value
    (∃ y : tower, y^2=rationalShift hp.out.pos a/a) →
    ∃ (v k : tower) (θ : Gamma0 M →* Mu), v≠0 ∧ k≠0 ∧ a=towerMultiply hp.out.pos v*k^2 ∧
      ∀ g : Gamma0 M, modularGroupAction g.val v=(towerMu (θ g)).val*v := by
  let np := Nat.mul_pos hp.out.pos hM
  let od := odd.mul oddM
  let v := (twistGenerator np od c w).value
  let u := fieldEmbedding (r*M) f.toMul.val
  intro rad rt
  have nv : v≠0 := by
    intro eg
    have h := twistGenerator_valuation np od c w (⟨Complex.I,by simp⟩ : UpperHalfPlane)
    exact zero_ne_one (by simpa only [show (twistGenerator np od c w).value=0 from eg,map_zero] using h)
  apply descent_of_translation_square odd hM cop (u*v)
    (mul_ne_zero ((map_ne_zero (fieldEmbedding (r*M))).mpr f.toMul.ne_zero) nv) _ rt
  intro g hg
  let t : Gamma0 (r*M) := ⟨g,hg⟩
  let χ : Mu := ⟨twistCharacter (r*M) c t,2,twistCharacter_four c t⟩
  have coeff : (constantGenerator (twistScalar c t)).value=(towerMu χ).val :=
    Subtype.ext ((constantGenerator_val _).trans (towerMu_expansion χ).symm)
  have first : modularSlash g u=u := (rationalFixedEmbedding (r*M) f.toMul.val).property g hg
  have second : modularSlash g v=(towerMu χ).val*v := (twistGenerator_slash np od c w t).trans (congrArg (·*v) coeff)
  refine ⟨χ,?_⟩
  rw [map_mul,first,second]
  ac_rfl

end OggCES.J0.DyadicCohomology

