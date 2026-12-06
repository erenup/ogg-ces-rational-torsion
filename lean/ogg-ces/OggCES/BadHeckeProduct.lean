import OggCES.FrickeDegeneracy

/-! The bad-prime U operator is the norm over the dilation projection of
the ordinary forgetful pullback. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open UpperHalfPlane Function Filter HeckeBranches
open scoped MatrixGroups Topology Polynomial

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))
local notation "A" => GlobalTate.field ℚ N hn.ne'
local notation "B" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

def onFunctions : IntegralFourier.Functions N →+ IntegralFourier.Functions N :=
  let := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  let f := (Degeneracy.fourierEquiv hn.ne').symm.toMonoidHom.comp ((Algebra.norm A).comp
    ((Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)).toMonoidHom.comp
      (Degeneracy.fourierEquiv hn.ne').toMonoidHom))
  (Units.map f).toAdditive

variable [NeZero N] (bad : r ∣ N) (z : ℍ)

include bad in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem divided_norm (x : B) :
    letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    rational hn z 1 (Algebra.norm A x) = ∏ j : ZMod r, dividedBranch hn z j x := by
  let := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  let : FiniteDimensional A B := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).1
  let : Algebra.IsSeparable A B := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).2
  have size : Fintype.card (ZMod r) = Module.finrank A B := (ZMod.card r).trans (divided_degree hn bad).symm
  exact norm_product (K:=A) (L:=B) (rational hn z 1) (dividedBranch hn z)
    (restrict_divided hn z) (dividedBranch_injective hn z) size x

include bad in
set_option maxHeartbeats 1200000 in
theorem onFunctions_product (u : IntegralFourier.Functions N) :
    rational hn z 1 (FourierDivisor.function hn.ne' (onFunctions (r:=r) hn u).toMul.val) =
      ∏ j : ZMod r, dividedBranch hn z j (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)
        (FourierDivisor.function hn.ne' u.toMul.val)) := by
  let := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  rw [← divided_norm hn bad z]
  congr 1
  change (Degeneracy.fourierEquiv hn.ne') ((Degeneracy.fourierEquiv hn.ne').symm _) = _
  exact RingEquiv.apply_symm_apply _ _

omit [Fact r.Prime] [NeZero N] in
theorem representative_function (x : A) : ∃ F : ℍ → ℂ,
    (∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ w : ℍ, F (g • w) = F w) ∧
    ∀ w : ℍ, (rational hn w 1 x).val = ((F ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) := by
  obtain ⟨P,Q,nq,e⟩ := rational_expression hn x
  let F := functionValue hn P / functionValue hn Q
  refine ⟨F,fun g hg w ↦ congrArg₂ (· / ·) (functionValue_invariant hn P g hg w)
    (functionValue_invariant hn Q g hg w),fun w ↦ ?_⟩
  have orig (S : ℚ[X][X]) : (rational hn w 1 (polynomialValue hn S)).val =
      ((functionValue hn S ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) := by
    apply evaluate_germ hn w
    · exact first_germ hn w 1
    · simpa only [one_smul] using second_germ hn w 1
  rw [← e,map_div₀]
  exact value_div ((map_ne_zero _).mpr nq) _ _ (orig P) (orig Q)

include bad in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The norm defining U_r has the classical r translated branches at every
complex point, also when r occurs in the level with higher multiplicity. -/
theorem classical_product (u : IntegralFourier.Functions N) :
    ∃ F : ℍ → ℂ, (∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ w : ℍ, F (g • w) = F w) ∧
      ∀ w : ℍ, (rational hn w 1 (FourierDivisor.function hn.ne' u.toMul.val)).val =
        ((F ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) ∧
      (rational hn w 1 (FourierDivisor.function hn.ne' (onFunctions (r:=r) hn u).toMul.val)).val =
        ((fun q : ℂ ↦ ∏ j : ZMod r, F (GoodHecke.divided r (hp).pos j.val (ofComplex q))) :
          Germ (𝓝[≠] (w:ℂ)) ℂ) := by
  classical
  let x := FourierDivisor.function hn.ne' u.toMul.val
  let f := Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)
  obtain ⟨F,inv,rep⟩ := representative_function hn x
  refine ⟨F,inv,fun w ↦ ⟨rep w,?_⟩⟩
  have higher (y : ℍ) : (rational hb y 1 (f x)).val = ((F ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (y:ℂ)) ℂ) := by
    have h := RingHom.congr_fun (restrict_branch hn y (1 : GoodHecke.group N) (r:=r)) x
    exact (congrArg Subtype.val h).trans (rep y)
  let funs (j : ZMod r) (t : ℂ) := F (GoodHecke.divided r (hp).pos j.val (ofComplex t))
  have h (j : ZMod r) : (dividedBranch hn w j (f x)).val = (funs j : Germ (𝓝[≠] (w:ℂ)) ℂ) :=
    dividedBranch_value hn w j _ F (higher _)
  rw [onFunctions_product hn bad w]
  calc
    _ = ∏ j : ZMod r, (dividedBranch hn w j (f x)).val :=
      map_prod (DiscCenter.germs (w:ℂ)).subtype (fun j : ZMod r ↦ dividedBranch hn w j (f x)) Finset.univ
    _ = ∏ j : ZMod r, (funs j : Germ (𝓝[≠] (w:ℂ)) ℂ) := Finset.prod_congr rfl (fun j _ ↦ h j)
    _ = ((∏ j : ZMod r, funs j : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) := (map_prod (Germ.coeRingHom _) _ _).symm
    _ = _ := by congr 1; funext t; simp only [Finset.prod_apply]; rfl

end OggCES.J0.BadHecke
