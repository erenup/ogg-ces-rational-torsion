import OggCES.CubicCyclicAverage
import OggCES.CubicInteriorOrders
import OggCES.DeepCubicTowerPattern

/-! # Cyclic descent on the rational modular function fields at three -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter CongruenceSubgroup IntegralFourier PadicDisc TernaryUnits
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

theorem galois_divide {r : ℕ} (hr : 0<r) (σ : GalQ) (x : tower) :
    towerGalois σ (towerDivide hr x)=towerDivide hr (towerGalois σ x) :=
  Subtype.ext (divideHahn_galois hr (complexLift σ).toRingEquiv x.val)

theorem galois_multiply {r : ℕ} (hr : 0<r) (σ : GalQ) (x : tower) :
    towerGalois σ (towerMultiply hr x)=towerMultiply hr (towerGalois σ x) := by
  apply (towerDivide hr).injective
  rw [← galois_divide,towerDivide_multiply,towerDivide_multiply]

theorem multiply_fixed {M r : ℕ} (hr : 0<r) {b : tower} (fixed : b ∈ slashFixed (descentSubgroup M r)) :
    towerMultiply hr b ∈ slashFixed (Gamma0 (r*M)) := by
  intro g hg
  obtain ⟨k,⟨mem,rel⟩,_⟩ := dilation_existsUnique hr g hg
  apply (towerDivide hr).injective
  rw [divide_slash hr rel,towerDivide_multiply,fixed k mem]

/-- The cyclic descent lemma of the manuscript. The root character is
trivial, the order at ∞ is divisible by three, and all analytic interior
orders are divisible by three. The factors lie in the rational function
fields at M and 3M. -/
theorem cyclic_descent {M : ℕ} (mp : 0<M) (three : 3 ∣ M) (f : Functions (3*M))
    (inside : InteriorMultiple 3 f) (order : (3:ℤ) ∣ cuspOrder f)
    (trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0<3) f).val 1) :
    ∃ (v : Functions M) (h : Functions (3*M)), InteriorMultiple 3 v ∧
      f.toMul.val = degeneracy (by decide : 3≠0) (dvd_refl (3*M)) v.toMul.val * h.toMul.val^3 ∧
      ∀ n, rationalFourierPattern 3 (3*M) f n = patternB 3 (rationalFourierPattern 3 M v) n := by
  let rp : 0<3 := by decide
  let x := towerDivide rp (fieldEmbedding (3*M) f.toMul.val)
  have nf := (map_ne_zero (fieldEmbedding (3*M))).mpr f.toMul.ne_zero
  have nx : x≠0 := (map_ne_zero _).mpr nf
  have fixed := towerDivide_mem_descent rp (rationalFixedEmbedding (3*M) f.toMul.val).property
  have rx (σ : GalQ) : towerGalois σ x=x := by
    have h := ((gammaZero_rational_fixed (Nat.mul_pos rp mp) (fieldEmbedding (3*M) f.toMul.val)).mpr
      ⟨f.toMul.val,rfl⟩).2 σ
    exact (galois_divide rp σ _).trans (congrArg (towerDivide rp) (Subtype.ext h))
  obtain ⟨k,hk⟩ := order
  have integral : ∃ k : ℤ, x.val.order=k := by
    refine ⟨k,?_⟩
    change (towerDivide rp (fieldEmbedding (3*M) f.toMul.val)).val.order=_
    rw [divide_order rp _ nf,embedding_order,hk,Int.cast_mul]
    push_cast
    ring
  obtain ⟨b,V,nb,nV,bfix,Vfix,br,Vr,eqn⟩ := cyclic_factors three x nx fixed rx integral trivial
  obtain ⟨v,ev⟩ := (gammaZero_rational_fixed mp V).mp ⟨Vfix,fun σ ↦ congrArg Subtype.val (Vr σ)⟩
  obtain ⟨h,eh⟩ := (gammaZero_rational_fixed (Nat.mul_pos rp mp) (towerMultiply rp b)).mp
    ⟨multiply_fixed rp bfix,fun σ ↦ congrArg Subtype.val ((galois_multiply rp σ b).trans (congrArg _ (br σ)))⟩
  have nv : v≠0 := fun z ↦ nV (ev.symm.trans (by rw [z,map_zero]; rfl))
  have nh : h≠0 := fun z ↦ ((map_ne_zero (towerMultiply rp)).mpr nb)
    (eh.symm.trans (by rw [z,map_zero]; rfl))
  let v' : Functions M := Additive.ofMul (Units.mk0 v nv)
  let h' : Functions (3*M) := Additive.ofMul (Units.mk0 h nh)
  have rep : x=fieldEmbedding M v'.toMul.val*b^3 := by
    change x=(rationalFixedEmbedding M v).val*b^3
    rwa [ev]
  have field_eqn : f.toMul.val = degeneracy rp.ne' (dvd_refl (3*M)) v*h^3 := by
    apply (fieldEmbedding (3*M)).injective
    have e := congrArg (towerMultiply rp) eqn
    change towerMultiply rp (towerDivide rp (fieldEmbedding (3*M) f.toMul.val)) = _ at e
    rw [towerMultiply_divide,map_mul,map_pow,← ev,multiply_degeneracy rp (dvd_refl (3*M)),← eh] at e
    rw [map_mul,map_pow]
    exact e
  refine ⟨v',h',lower_interior rp f v' b nb rep inside,field_eqn,?_⟩
  let w : Functions (3*M) := (Units.map (degeneracy rp.ne' (dvd_refl (3*M))).toMonoidHom).toAdditive v'
  have sum : f=w+3 • h' := Additive.toMul.injective (Units.ext field_eqn)
  intro n
  rw [sum,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,
    show ((3:ℕ):ZMod 3)=0 from by decide,zero_mul,add_zero]
  exact pattern_of_dilation 3 rp.ne' _ v' w rfl n

end OggCES.J0.CubicDescent
