import OggCES.IntegerCokernelCertificate

/-! # An integral certificate for the full Bernoulli matrix at level 13

Rows are indexed by cusp codes 0,2,…,6 and columns by the basis exponents
1,…,6. The four matrix identities below are checked using integer
arithmetic in the Lean kernel.
-/

namespace OggCES.J1.Cuspidal.Smith13
open OggCES.IntegerCokernel Matrix

set_option maxHeartbeats 2000000

def moduli : Fin 1 → ℕ := ![19]

def divisorMatrix : Matrix (Fin 6) (Fin 6) ℤ := ofRows #[
    #[13, -10, -5, -11, -2, -4],
    #[37, -29, -15, -32, -6, -11],
    #[-11, 8, 4, 10, 2, 3],
    #[-47, 36, 19, 40, 7, 15],
    #[-71, 55, 28, 60, 12, 22],
    #[-83, 65, 32, 71, 13, 26]
  ]

private def C : Matrix (Fin 1) (Fin 6) ℤ := ofRows #[
    #[-4, 1, 4, -6, 5, -8]
  ]

private def L : Matrix (Fin 6) (Fin 1) ℤ := ofRows #[
    #[48],
    #[136],
    #[-40],
    #[-168],
    #[-260],
    #[-313]
  ]

private def Q : Matrix (Fin 6) (Fin 6) ℤ := ofRows #[
    #[9, -1, -3, 5, -4, 7],
    #[-21, 5, 21, -33, 27, -43],
    #[23, -6, -22, 33, -27, 43],
    #[-1, 1, 5, -6, 5, -8],
    #[5, 0, -1, 2, -1, 3],
    #[5, 1, 0, 1, 0, 1]
  ]

private def B : Matrix (Fin 6) (Fin 1) ℤ := ofRows #[
    #[15],
    #[-103],
    #[103],
    #[-20],
    #[7],
    #[1]
  ]

private def W : Matrix (Fin 1) (Fin 6) ℤ := ofRows #[
    #[28, -22, -11, -24, -4, -9]
  ]

private def Z : Matrix (Fin 1) (Fin 1) ℤ := ofRows #[
    #[105]
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- The cokernel of the displayed divisor matrix, certified by the four integral identities. -/
noncomputable def integerQuotientEquiv :
    ((Fin 6 → ℤ) ⧸ divisorMatrix.mulVecLin.toAddMonoidHom.range) ≃+ (∀ j, ZMod (moduli j)) :=
  equivOfRelations divisorMatrix moduli C L Q B W Z (eq_of_tableEq (by decide +kernel))
    (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel))

end OggCES.J1.Cuspidal.Smith13
