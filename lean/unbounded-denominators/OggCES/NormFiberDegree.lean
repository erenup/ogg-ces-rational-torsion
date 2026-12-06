module
public import OggCES.AffineResidueComparison
public import OggCES.ReciprocalRatFunc

/-! The degree supported on an individual closed base fiber is the
corresponding coefficient of divisor pushforward times its residue degree. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open IsDedekindDomain NormPushforward
open scoped Polynomial
variable (k R S : Type) [Field k] [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Module.Finite R S]

theorem residueDegree_under (w : HeightOneSpectrum S) :
    Module.finrank k (S ⧸ w.asIdeal) =
      Module.finrank k (R ⧸ (w.under R).asIdeal) * w.asIdeal.inertiaDeg R := by
  let v := w.under R
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let : w.asIdeal.IsMaximal := w.isMaximal
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field _
  let : Field (S ⧸ w.asIdeal) := Ideal.Quotient.field _
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal,Module.finrank_mul_finrank]

open Classical in
theorem fiber_degree (v : HeightOneSpectrum R) (d : HeightOneSpectrum S →₀ ℤ) :
    affineDegree k S (d.filter fun w ↦ w.under R = v) =
      (pushDivisor R S d v) * Module.finrank k (R ⧸ v.asIdeal) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add d e hd he => simp [hd,he,add_mul]
  | single w n =>
    by_cases h : w.under R = v
    · subst v
      rw [Finsupp.filter_single_of_pos (fun t : HeightOneSpectrum S ↦ t.under R = w.under R) rfl,affineDegree_single,push_single,Finsupp.single_eq_same,
        residueDegree_under k R S w,Nat.cast_mul]
      ring
    · rw [Finsupp.filter_single_of_neg (fun t : HeightOneSpectrum S ↦ t.under R = v) h,map_zero,push_single,Finsupp.single_eq_of_ne (Ne.symm h),zero_mul]

end OggCES.J0.CompactWeil
