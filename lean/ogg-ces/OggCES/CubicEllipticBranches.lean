import OggCES.CubicRationalTwist
import OggCES.CubicInteriorOrders

/-! # The action of a level stabilizer on the ordinary twist branches -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier CongruenceSubgroup Matrix ModularGroup UpperHalfPlane
open scoped MatrixGroups

/-- A matrix of Γ₀(rM) permutes the branches f(z+j/r) by multiplication by d²
modulo r when r divides M. This applies to every rational function at level rM. -/
theorem slash_rational_twist_branch {r M : ℕ} [Fact r.Prime] (bad : r ∣ M)
    (g : Gamma0 (r*M)) (f : Functions (r*M)) (j : ZMod r) :
    let hr := (Fact.out : r.Prime).pos
    let k := j*(g.val 1 1 : ZMod r)^2
    modularSlash g.val (fractionalShift hr j.val (fieldEmbedding (r*M) f.toMul.val)) =
      fractionalShift hr k.val (fieldEmbedding (r*M) f.toMul.val) := by
  let hr := (Fact.out : r.Prime).pos
  let k := j*(g.val 1 1 : ZMod r)^2
  let u : ℤ := j.val
  let v : ℤ := k.val
  let x := fieldEmbedding (r*M) f.toMul.val
  obtain ⟨G,⟨memG,rg⟩,_⟩ := dilation_existsUnique hr g.val g.property
  let H : SL(2,ℤ) := T^u*G*T^(-v)
  have cz : (G 1 0 : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (r:ℤ) ∣ (M:ℤ) by exact_mod_cast bad).trans (GoodHecke.lower_iff.mp memG.1))
  have bz : (G 0 1 : ZMod r) = 0 := memG.2
  have det := congrArg (Int.cast (R := ZMod r)) ((det_fin_two G.val).symm.trans G.property)
  have ad : (G 0 0 : ZMod r)*(G 1 1 : ZMod r)=1 := by simpa [cz] using det
  have equation : H 0 1 = G 0 1 + u*G 1 1 - (G 0 0 + u*G 1 0)*v := by
    change ((T^u : SL(2,ℤ)).val * G.val * (T^(-v) : SL(2,ℤ)).val) 0 1 = _
    rw [coe_T_zpow,coe_T_zpow]
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  have transM : T ∈ Gamma0 M := GoodHecke.lower_iff.mpr (by simp [coe_T])
  have memH : H ∈ descentSubgroup M r := by
    refine ⟨(Gamma0 M).mul_mem ((Gamma0 M).mul_mem ((Gamma0 M).zpow_mem transM u) memG.1)
      ((Gamma0 M).zpow_mem transM (-v)),?_⟩
    rw [equation]
    push_cast
    have uval : (u:ZMod r) = j := by simp [u]
    have vval : (v:ZMod r) = j*(G 1 1 : ZMod r)^2 := by simp [v,k,rg.2.2.2]
    rw [cz,bz,uval,vval]
    linear_combination -j*(G 1 1 : ZMod r)*ad
  obtain ⟨h,memh,rh⟩ := (mem_descentSubgroup_iff_lift hr.ne' H).mp memH
  have comm : T^u*G=H*T^v := by simp [H,mul_assoc]
  have fixh : modularSlash h x = x := (rationalFixedEmbedding (r*M) f.toMul.val).property h memh
  change modularSlash g.val (fractionalShift hr u x) = fractionalShift hr v x
  apply (towerDivide hr).injective
  calc
    _ = modularSlash (T^u*G) (towerDivide hr x) := by
      rw [divide_slash hr rg,divide_fractionalShift,modularSlash_mul]
    _ = modularSlash (H*T^v) (towerDivide hr x) := congrArg (fun A : SL(2,ℤ) ↦ modularSlash A (towerDivide hr x)) comm
    _ = towerDivide hr (fractionalShift hr v (modularSlash h x)) := by
      rw [divide_fractionalShift,divide_slash hr rh,modularSlash_mul]
    _ = _ := by rw [fixh]

/-- At a fixed point, the interior valuations are constant around each orbit of the
branch permutation. -/
theorem twist_branch_valuation_orbit {r M : ℕ} [Fact r.Prime] (bad : r ∣ M)
    (g : Gamma0 (r*M)) (z : ℍ) (fixg : g.val • z = z) (f : Functions (r*M)) (j : ZMod r) :
    let hr := (Fact.out : r.Prime).pos
    let F := fun i : ZMod r ↦ towerValuation z (fractionalShift hr i.val (fieldEmbedding (r*M) f.toMul.val))
    F j = F (j*(g.val 1 1 : ZMod r)^2) := by
  have eqn := congrArg (fun x : tower ↦ towerValuation z x) (slash_rational_twist_branch bad g f j)
  simpa only [towerValuation_slash,fixg] using eqn

end OggCES.J0.CubicDescent

