import OggCES.GoodHeckeFourier
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! The characteristic polynomial of the geometric good Hecke correspondence
on any function of level N, in the common Tate parameter for its branches. -/

section
noncomputable section

namespace OggCES.J0.HeckeBranches
open Function Polynomial
open scoped Polynomial

theorem charpoly_product {K L E I : Type*} [Field K] [Infinite K] [Field L] [Field E] [Fintype I]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (b : K →+* E) (f : I → L →+* E) (fix : ∀ i, (f i).comp (algebraMap K L) = b)
    (distinct : Injective f) (size : Fintype.card I = Module.finrank K L) (x : L) :
    (Algebra.lmul K L x).charpoly.map b = ∏ i, (X-C (f i x)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective b.injective).mono
  rintro _ ⟨t,rfl⟩
  have norm : ((Algebra.lmul K L x).charpoly).eval t = Algebra.norm K (algebraMap K L t-x) := by
    rw [LinearMap.eval_charpoly,Algebra.norm_apply,map_sub (Algebra.lmul K L)]
    rw [AlgHom.commutes]
  have total := norm_product b f fix distinct size (algebraMap K L t-x)
  change ((Algebra.lmul K L x).charpoly.map b).eval (b t) = _
  rw [Polynomial.eval_map_apply,norm,total]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,map_sub]
  exact Finset.prod_congr rfl fun i _ ↦ congrArg (·-f i x) (RingHom.congr_fun (fix i) t)

end OggCES.J0.HeckeBranches

namespace OggCES.J0.GoodFourier
open Function Polynomial HeckeBranches BadHecke
open scoped Polynomial

variable {p N : ℕ} [Fact p.Prime] (hn : 0<N) (cop : p.Coprime N)
local notation "pr" => (Fact.out : p.Prime)
local notation "big" => (level_pos p hn)
local notation "K" => GlobalTate.field ℚ N hn.ne'
local notation "L" => GlobalTate.field ℚ (p*N) (Nat.ne_of_gt (level_pos p hn))

def heckePolynomial (x : K) : K[X] :=
  letI := (forget (r:=p) hn).toAlgebra
  letI : FiniteDimensional K L := (Forgetful.finite_separable hn.ne' (big).ne' (dvd_mul_left N p)).1
  (Algebra.lmul K L (dilate (r:=p) hn x)).charpoly

set_option maxHeartbeats 1400000 in
theorem heckePolynomial_branches {E : Type*} [Field E] (ι : ℤ_[p] →+* E) (hi : Injective ι)
    {ζ : E} (hz : IsPrimitiveRoot ζ p) (x : K) :
    (heckePolynomial (p:=p) hn x).map (base ι hi hn (r:=p)) =
      ∏ i : Option (Fin p), (X-C (branch ι hi hn cop hz i (dilate (r:=p) hn x))) := by
  let : NeZero N := ⟨hn.ne'⟩
  let := (forget (r:=p) hn).toAlgebra
  let : FiniteDimensional K L := (Forgetful.finite_separable hn.ne' (big).ne' (dvd_mul_left N p)).1
  let : Algebra.IsSeparable K L := (Forgetful.finite_separable hn.ne' (big).ne' (dvd_mul_left N p)).2
  have size : Fintype.card (Option (Fin p))=Module.finrank K L := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact (ModularEquation.relative_field_degree hn cop).symm
  exact charpoly_product (base ι hi hn) (branch ι hi hn cop hz) (restrict_good ι hi hn cop hz)
    (branch_injective ι hi hn cop hz) size _

end OggCES.J0.GoodFourier
