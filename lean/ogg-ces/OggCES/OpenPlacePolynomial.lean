import OggCES.InteriorPolynomialOrder
import OggCES.OpenPlaceSeparation
import OggCES.ForgetfulPullback

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.OpenPlace
open IsDedekindDomain Polynomial Function GlobalTate UpperHalfPlane
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

theorem below_polynomial {N : ℕ} (hn : 0 < N) (v : HeightOneSpectrum (affineRing ℚ N hn.ne')) :
    ∃ (P : ℚ[X]) (z : ℍ), Irreducible P ∧ aeval (analyticJ z) P = 0 ∧
      ∀ D : ℚ[X], algebraMap ℚ[X] (affineRing ℚ N hn.ne') D ∈ v.asIdeal ↔ P ∣ D := by
  let p := v.under ℚ[X]
  let P := Submodule.IsPrincipal.generator p.asIdeal
  have sp : Ideal.span {P} = p.asIdeal := Ideal.span_singleton_generator _
  have nz : P ≠ 0 := fun e ↦ p.ne_bot (sp.symm.trans (Ideal.span_singleton_eq_bot.mpr e))
  have ir : Irreducible P := ((Ideal.span_singleton_prime nz).mp (sp.symm ▸ p.isPrime)).irreducible
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P (Polynomial.degree_pos_of_irreducible ir).ne'
  obtain ⟨z,rfl⟩ := analyticJ_surjective a
  refine ⟨P,z,ir,ha,fun D ↦ ?_⟩
  change D ∈ p.asIdeal ↔ P ∣ D
  rw [← sp,Ideal.mem_span_singleton]

end OggCES.J0.CongruenceFourier.OpenPlace
