import OggCES.PaperMainTheorems
import OggCES.EllipticMordellWeilClasses
import OggCES.GammaOneLevel49ExceptionalPoint
import OggCES.GammaOneFullClass25
import OggCES.GammaOneCuspDifferences49
import OggCES.GammaOneCuspDifferences121
import OggCES.FullTowerReciprocity
import OggCES.UpstreamHeckeCompatibility
import OggCES.GammaOneGoodReductionTorsion
import Lean.Util.CollectAxioms

/-! # Verification of the manuscript results

From the package directory, run `lake build +OggCES.PaperVerification`.
The names below resolve at elaboration time. The check follows the
dependencies of each declaration and reports any additional axiom.
-/

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``OggCES.J0.UpstreamModular.theoremA_all_levels,
    ``OggCES.J1.Cuspidal.theoremB_all_prime_levels,
    ``OggCES.J1.Cuspidal.prime_power_primary_cuspidal_and_saturation,
    ``OggCES.J0.UpstreamModular.gammaZero_open_factorization_all_primes,
    ``OggCES.J0.UpstreamModular.gammaZero_rational_function_factorization,
    ``OggCES.J1.Cuspidal.prime_power_affine_factorization_away,
    ``OggCES.J1.Cuspidal.prime_all_cuspidal_groups,
    ``OggCES.J0.UpstreamModular.shallow_three_primary_cuspidal,
    ``OggCES.CDT.WeakFields.integerCDT,
    ``OggCES.CDT.WeakFields.numberFieldCDT,
    ``OggCES.J0.ArchConvergence.all_weights_conjugate,
    ``OggCES.J0.CongruenceFourier.full_tower_reciprocity,
    ``OggCES.J0.UpstreamModular.jacobianEquiv,
    ``OggCES.J0.UpstreamModular.rationalJacobianEquiv,
    ``OggCES.J0.UpstreamModular.rational_hecke_compatible,
    ``OggCES.J1.GoodReduction.reduction_injective,
    ``OggCES.J1.GoodReduction.hecke_on_rational_torsion,
    ``OggCES.J0.CubicDescent.elliptic_orders_mod_three,
    ``OggCES.J0.CubicDescent.elliptic_residues_iff_j_factor,
    ``OggCES.J0.DyadicCharacter.odd_interior_elliptic_parity,
    ``OggCES.J0.DyadicCharacter.even_level_elliptic_parity,
    ``OggCES.J0.EllipticDivisors.odd_elliptic_subset_mordell_weil,
    ``OggCES.J0.EllipticDivisors.cubic_elliptic_mordell_weil,
    ``OggCES.J1.Cuspidal.At25.rationalCuspidal_eq_differences,
    ``OggCES.J1.Cuspidal.At25.rationalCuspidalEquiv,
    ``OggCES.J1.Cuspidal.At25.cuspDifferencesEquiv,
    ``OggCES.J1.Cuspidal.At49.cuspidalQuotientEquiv,
    ``OggCES.J1.Cuspidal.At49.rationalCuspidalEquiv,
    ``OggCES.J1.Cuspidal.At49.cuspDifferencesEquiv,
    ``OggCES.J1.Cuspidal.At49.marked_fricke_cusp_class,
    ``OggCES.J1.Cuspidal.At121.cuspidalQuotientEquiv,
    ``OggCES.J1.Cuspidal.At121.rationalCuspidalEquiv,
    ``OggCES.J1.Cuspidal.At121.cuspDifferencesEquiv]
  for result in results do
    for axiomName in ← collectAxioms result do
      unless allowed.contains axiomName do
        throwError "The proof of {result} depends on {axiomName}."

