import OggCES.GammaOneForgetfulPicardMaps
import OggCES.CuspidalRepresentativesAgree
import Definitions.Def_AlgebraicCurve_GluedPic0Pushforward

/-! # Descent of primary cuspidal containment along the forgetful cover -/

noncomputable section
namespace OggCES.J1.Forgetful

open AlgebraicCurve ModularCurve OggCES.J0.UpstreamModular
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "φ" => forgetfulMap N
local notation "integ" => forgetful_integral N

private theorem norm_support (D : Cuspidal.invariantPoleDivisors N) :
    Pic0.pushforwardAlongDegZero φ integ D.val ∈ ModularCurve.Cuspidal.geometricDivisors N := by
  intro v hv
  apply Divisor.pushforwardAlong_apply_eq_zero φ integ D.val.val v
  intro w hw
  apply D.property.1
  rw [← forgetful_j, w.ord_restrictAlong φ integ, hw]
  exact mul_nonneg (by positivity) hv

private theorem norm_fixed (D : Cuspidal.invariantPoleDivisors N) (σ : Cuspidal.GaloisGroup) :
    arithmeticGalois (modularFunctionFieldFull N) σ • Divisor.pushforwardAlong φ integ D.val.val =
      Divisor.pushforwardAlong φ integ D.val.val :=
  (SemilinearAut.pushforwardAlong_smul φ integ
    (P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.ModularCurve.intertwines_arith
      (modularFunctionFieldFull N) (x1FunctionField N) φ (coe_inclusionBar C (field_inclusion N)) σ) D.val.val).symm.trans
    (congrArg (Divisor.pushforwardAlong φ integ) (D.property.2 σ))

/-- The norm of an invariant cuspidal representative on X₁(N) is an invariant
cuspidal representative on X₀(N). -/
theorem push_cuspidal (x : Cuspidal.rationalJOne N) (y : rationalJZero N)
    (eqn : push N x.val = y.val) (hx : x ∈ Cuspidal.rationalCuspidalClasses N) :
    y ∈ rationalCuspidalPoints N := by
  obtain ⟨D,rep⟩ := hx
  apply (mem_rationalCuspidalPoints_iff_invariant_representative N y).mpr
  refine ⟨Pic0.pushforwardAlongDegZero φ integ D.val,⟨norm_support N D,norm_fixed N D⟩,?_⟩
  have ex : Pic0.mk D.val = x.val := congrArg (fun t : Cuspidal.rationalJOne N ↦ t.val) rep
  exact (push_mk N D.val).symm.trans ((congrArg (push N) ex).trans eqn)

private theorem mem_of_coprime_multiples {G : Type*} [AddCommGroup G] (A : AddSubgroup G) (x : G)
    {a b : ℕ} (cop : a.Coprime b) (ha : a • x=0) (hb : b • x∈A) : x∈A := by
  let q := QuotientAddGroup.mk' A
  have lo : a • q x=0 := (q.map_nsmul a x).symm.trans ((congrArg q ha).trans q.map_zero)
  have hi : b • q x=0 := (q.map_nsmul b x).symm.trans ((QuotientAddGroup.eq_zero_iff (N:=A) (b • x)).mpr hb)
  exact (QuotientAddGroup.eq_zero_iff (N:=A) x).mp (AddMonoid.addOrderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes cop (addOrderOf_dvd_iff_nsmul_eq_zero.mpr lo)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi)))

/-- Containment on J₁ descends to J₀ whenever the torsion prime is coprime
to φ(N). -/
theorem primary_descent {ℓ : ℕ} (cop : ℓ.Coprime N.totient)
    (upper : AddCommGroup.primaryComponent (Cuspidal.rationalJOne N) ℓ ≤ Cuspidal.rationalCuspidalClasses N) :
    AddCommGroup.primaryComponent (rationalJZero N) ℓ ≤ rationalCuspidalPoints N := by
  intro x hx
  obtain ⟨k,hk⟩ := hx
  let d := finrankAlong C φ
  have hx' : pull N x ∈ AddCommGroup.primaryComponent (Cuspidal.rationalJOne N) ℓ :=
    ⟨k,((pull N).map_nsmul (ℓ^k) x).symm.trans ((congrArg (pull N) hk).trans (pull N).map_zero)⟩
  have ry : push N (pull N x).val = (d • x : rationalJZero N).val :=
    (push_pull N x).trans (((rationalJZero N).subtype.map_nsmul d x).symm)
  exact mem_of_coprime_multiples (rationalCuspidalPoints N) x
    ((Nat.Coprime.of_dvd_right (finite_and_degree_dvd N).2 cop).pow_left k) hk
    (push_cuspidal N (pull N x) (d • x) ry (upper hx'))

end OggCES.J1.Forgetful

