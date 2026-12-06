import OggCES.CubicEtaCuspOrder

/-! # The discriminant quotient with exact cusp order and zero cubic Euler pattern -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor CongruenceFourier CubicCharacter PadicDisc TernaryUnits
  ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

/-- Equality of analytic representatives determines a rational modular function. -/
theorem unique_eta_representative {N : ℕ} {f g : Functions N} {H : ℍ → ℂ}
    (rf : RationalUnit.RepresentsUnit f H) (rg : RationalUnit.RepresentsUnit g H) : f = g := by
  obtain ⟨i,fi,ei⟩ := rf
  obtain ⟨j,fj,ej⟩ := rg
  apply Additive.toMul.injective
  apply Units.ext
  apply (fieldEmbedding N).injective
  exact ei.symm.trans ((RationalUnit.generator_value_eq_of_eq (fi.trans fj.symm)).trans ej)

/-- Δ(sz)/Δ(z) has order s−1 at infinity, is a rational modular unit, and has
identically zero cubic Euler pattern at every positive multiple N of s. -/
theorem discriminant_pair_unit {N s : ℕ} (np : 0 < N) (lev : s ∣ N) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (fun z : ℍ ↦ (eta ((s:ℂ)*z)/eta z)^24) ∧
      openDivisor np.ne' f = 0 ∧ cuspOrder f = (s:ℤ)-1 ∧ rationalFourierPattern 3 N f = 0 := by
  have ms : s ∈ N.divisors := Nat.mem_divisors.mpr ⟨lev,np.ne'⟩
  have mo : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N,np.ne'⟩
  let a := pair s 1
  let r := fun k ↦ 24*a k
  let b := (s:ℤ)-1
  have wt : ∑ k ∈ N.divisors, a k = 0 := pair_sum ms mo
  have inv := etaProduct_invariant N r (by simp [r,← Finset.mul_sum,wt]) (fun d ↦ ⟨a d,rfl⟩)
  have ord : ∑ k ∈ N.divisors, (k:ℤ)*r k = 24*b := by
    rw [show r = fun k ↦ 24*pair s 1 k from rfl,weighted_pair ms mo]
    simp [b,mul_comm]
  obtain ⟨f,rep,df,of'⟩ := eta_unit_with_order np r b ord inv (fun g ↦ (etaProduct_order_at_gammaZero_cusp N np g a wt).1)
  have ana : etaProduct N r = (fun z : ℍ ↦ (eta ((s:ℂ)*z)/eta z)^24) := by
    funext z
    simpa [r,a] using pair_product ms mo 24 z
  refine ⟨f,ana ▸ rep,df,of',?_⟩
  have eqr : (fun k ↦ 8*(3*a k)) = r := by funext k; dsimp [r]; ring
  obtain ⟨g,rg,_,pg⟩ := rational_eta_eight np (fun k ↦ 3*a k) (by rw [← Finset.mul_sum,wt,mul_zero]) b
    (by simpa only [← eqr] using ord) (eqr ▸ inv)
  rw [unique_eta_representative rep (eqr ▸ rg)]
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [pg (n+1) (Nat.succ_pos n),eqr]
    change ((etaExponent N (fun k ↦ 24*pair s 1 k) (n+1) : ℤ):ZMod 3) = 0
    rw [pair_euler ms mo,Int.cast_mul,show ((24:ℤ):ZMod 3)=0 by decide,zero_mul]

end OggCES.J0.CubicDescent
