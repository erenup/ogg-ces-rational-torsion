module

public import OggCES.DiscValuation
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.RingTheory.Valuation.Algebraic
public import Mathlib.RingTheory.Localization.Integral

/-! Algebraicity of the coordinates of zeros and poles of arithmetic functions.
An order on a finite extension of ℚ(j) above a transcendental j-value would
be trivial on the base, hence also on every nonzero algebraic element. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.DiscCenter

open Filter Polynomial WithZero
open scoped Topology Polynomial RatFunc

variable {L : Type*} [NontriviallyNormedField L] [CharZero L]

/-- Once the rational coordinate is represented by an analytic function J,
the map on every rational polynomial is polynomial evaluation in its germ. -/
theorem polynomial_germ_of_coordinate {β : L} (ρ : RatFunc ℚ →+* germs β) (J : L → L)
    (coordinate : (ρ RatFunc.X).val = (J : Germ (𝓝[≠] β) L)) (P : ℚ[X]) :
    (ρ (algebraMap ℚ[X] (RatFunc ℚ) P)).val =
      ((fun z ↦ aeval (J z) P) : Germ (𝓝[≠] β) L) := by
  let V : ℚ[X] →+* (L → L) := RingHom.pi fun z ↦ (aeval (J z)).toRingHom
  let left := (germs β).subtype.comp (ρ.comp (algebraMap ℚ[X] (RatFunc ℚ)))
  let right := (Germ.coeRingHom (𝓝[≠] β)).comp V
  have eqn : left = right := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change (ρ (algebraMap ℚ[X] (RatFunc ℚ) X)).val = ((V X : L → L) : Germ (𝓝[≠] β) L)
    have hV : V X = J := funext fun z ↦ Polynomial.aeval_X (J z)
    rwa [hV,RatFunc.algebraMap_X]
  exact congrArg (fun h : ℚ[X] →+* Germ (𝓝[≠] β) L ↦ h P) eqn

/-- At a zero or pole of any nonzero algebraic function of J, the finite
value of J is algebraic over the integers. The result applies to both signs
of the order and uses no algebraicity of the disk parameter. -/
theorem algebraic_coordinate_of_nontrivial_order [az : Algebra ℤ L] {β : L} {K : Type*}
    [Field K] [Algebra (RatFunc ℚ) K] (ρ : K →+* germs β)
    (J : L → L) (hol : AnalyticAt L J β)
    (coordinate : (ρ (algebraMap (RatFunc ℚ) K RatFunc.X)).val = (J : Germ (𝓝[≠] β) L))
    (x : K) (nx : x ≠ 0) (ax : IsAlgebraic (RatFunc ℚ) x)
    (order : germValuation β (ρ x) ≠ 1) : IsAlgebraic ℤ (J β) := by
  obtain rfl : az = Ring.toIntAlgebra L := Subsingleton.elim _ _
  apply (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr
  by_contra tr
  let r := ρ.comp (algebraMap (RatFunc ℚ) K)
  let v := (germValuation β).comap ρ
  have pv (P : ℚ[X]) (np : P ≠ 0) :
      germValuation β (r (algebraMap ℚ[X] (RatFunc ℚ) P)) = 1 := by
    have hn : aeval (J β) P ≠ 0 := fun h ↦ tr ⟨P,np,h⟩
    let Q := P.map (algebraMap ℚ L)
    have fun_eq : (fun z ↦ aeval (J z) P) = (fun z ↦ Q.eval z) ∘ J := by
      funext z
      simp [Q, Polynomial.eval_map,Polynomial.aeval_def]
    have analytic : AnalyticAt L (fun z ↦ aeval (J z) P) β := by
      rw [fun_eq]
      exact ((AnalyticOnNhd.eval_polynomial (𝕜 := L) Q) _ (Set.mem_univ _)).comp hol
    change expNegOrder (germOrder β (r (algebraMap ℚ[X] (RatFunc ℚ) P)).val) = 1
    rw [polynomial_germ_of_coordinate r J coordinate]
    change expNegOrder (meromorphicOrderAt (fun z ↦ aeval (J z) P) β) = 1
    rw [analytic.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn]
    rfl
  have rv (a : RatFunc ℚ) (na : a ≠ 0) : germValuation β (r a) = 1 := by
    conv_lhs => rw [← a.num_div_denom]
    rw [map_div₀,map_div₀,pv _ (RatFunc.num_ne_zero na),pv _ a.denom_ne_zero,div_one]
  obtain ⟨n,a,hn,_,e⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic ax
  have vx : v x ≠ 0 := (map_ne_zero v).mpr nx
  have na : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n vx (by simpa using e)
  change (germValuation β (ρ x))^n = germValuation β (r a) at e
  rw [rv _ na] at e
  exact order ((pow_eq_one_iff_of_nonneg zero_le hn.ne').mp e)

end OggCES.J0.DiscCenter
