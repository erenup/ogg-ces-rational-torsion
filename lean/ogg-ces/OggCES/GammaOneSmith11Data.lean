import OggCES.IntegerCokernelCertificate

/-! # An integral certificate for the full Bernoulli matrix at level 11

Rows are indexed by cusp codes 0,2,…,5 and columns by the basis exponents
1,…,5. The four matrix identities below are checked using integer
arithmetic in the Lean kernel.
-/

namespace OggCES.J1.Cuspidal.Smith11
open OggCES.IntegerCokernel Matrix

set_option maxHeartbeats 2000000

def moduli : Fin 1 → ℕ := ![5]

def divisorMatrix : Matrix (Fin 5) (Fin 5) ℤ := ofRows #[
    #[11, -3, -8, -4, -2],
    #[13, -4, -10, -5, -2],
    #[-23, 6, 17, 9, 4],
    #[-47, 13, 35, 17, 9],
    #[-59, 17, 43, 22, 11]
  ]

private def C : Matrix (Fin 1) (Fin 5) ℤ := ofRows #[
    #[2, 2, 1, -1, -2]
  ]

private def L : Matrix (Fin 5) (Fin 1) ℤ := ofRows #[
    #[-10],
    #[-12],
    #[21],
    #[43],
    #[54]
  ]

private def Q : Matrix (Fin 5) (Fin 5) ℤ := ofRows #[
    #[6, 1, 1, 0, -1],
    #[1, -1, -1, 0, 1],
    #[2, -1, 0, 1, 0],
    #[4, 0, 1, 0, 1],
    #[5, 1, 0, 1, 1]
  ]

private def B : Matrix (Fin 5) (Fin 1) ℤ := ofRows #[
    #[-3],
    #[1],
    #[1],
    #[1],
    #[1]
  ]

private def W : Matrix (Fin 1) (Fin 5) ℤ := ofRows #[
    #[38, -11, -28, -14, -7]
  ]

private def Z : Matrix (Fin 1) (Fin 1) ℤ := ofRows #[
    #[-35]
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- The cokernel of the displayed divisor matrix, certified by the four integral identities. -/
noncomputable def integerQuotientEquiv :
    ((Fin 5 → ℤ) ⧸ divisorMatrix.mulVecLin.toAddMonoidHom.range) ≃+ (∀ j, ZMod (moduli j)) :=
  equivOfRelations divisorMatrix moduli C L Q B W Z (eq_of_tableEq (by decide +kernel))
    (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel))

end OggCES.J1.Cuspidal.Smith11
