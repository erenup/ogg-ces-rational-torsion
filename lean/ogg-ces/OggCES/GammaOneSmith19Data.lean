import OggCES.IntegerCokernelCertificate

/-! # An integral certificate for the full Bernoulli matrix at level 19

Rows are indexed by cusp codes 0,2,…,9 and columns by the basis exponents
1,…,9. The four matrix identities below are checked using integer
arithmetic in the Lean kernel.
-/

namespace OggCES.J1.Cuspidal.Smith19
open OggCES.IntegerCokernel Matrix

set_option maxHeartbeats 2000000

def moduli : Fin 1 → ℕ := ![4383]

def divisorMatrix : Matrix (Fin 9) (Fin 9) ℤ := ofRows #[
    #[19, -5, -7, -6, -2, -14, -4, -10, -13],
    #[157, -42, -59, -51, -18, -117, -34, -83, -107],
    #[73, -20, -28, -24, -8, -53, -15, -39, -51],
    #[1, -1, -1, 0, 1, -1, -1, -1, 0],
    #[-59, 15, 22, 20, 6, 43, 13, 32, 40],
    #[-107, 28, 41, 34, 11, 80, 23, 56, 74],
    #[-143, 38, 54, 45, 16, 106, 30, 77, 98],
    #[-167, 45, 62, 53, 19, 123, 37, 88, 115],
    #[-179, 49, 66, 58, 19, 133, 38, 95, 123]
  ]

private def C : Matrix (Fin 1) (Fin 9) ℤ := ofRows #[
    #[1614, -2141, 247, 1634, 484, 1655, 456, 1056, 1145]
  ]

private def L : Matrix (Fin 9) (Fin 1) ℤ := ofRows #[
    #[4835160],
    #[39890070],
    #[18534780],
    #[402930],
    #[0],
    #[45128160],
    #[6684975],
    #[-71754174],
    #[-146737579]
  ]

private def Q : Matrix (Fin 9) (Fin 9) ℤ := ofRows #[
    #[-429625055, 569905364, -65748073, -434948792, -128834281, -440538709, -121381058, -281092977, -304783578],
    #[70357332437, -93330265643, 10767200193, 71229170509, 21098481350, 72144600485, 19877908049, 46033050219, 49912729641],
    #[-69942820150, 92780407646, -10703764918, -70809521763, -20974179029, -71719558456, -19760796771, -45761845154, -49618667331],
    #[22833973089, -30289675577, 3494418434, 23116921949, 6847362438, 23414018253, 6451234032, 14939699864, 16198822296],
    #[197586992, -262102694, 30237910, 200035405, 59251613, 202606239, 55823834, 129276247, 140171688],
    #[4002099, -5308853, 612465, 4051689, 1200133, 4103761, 1130704, 2618472, 2839158],
    #[-223901, 297012, -34265, -226678, -67143, -229591, -63259, -146494, -158841],
    #[472, -622, 72, 475, 141, 481, 133, 307, 333],
    #[3, 1, 0, 0, 0, 0, 0, 0, 0]
  ]

private def B : Matrix (Fin 9) (Fin 1) ℤ := ofRows #[
    #[1166695567],
    #[-191063313551],
    #[189937658437],
    #[-62008242902],
    #[-536569877],
    #[-10868147],
    #[608035],
    #[-1274],
    #[1]
  ]

private def W : Matrix (Fin 1) (Fin 9) ℤ := ofRows #[
    #[-214, 57, 80, 69, 24, 159, 46, 113, 147]
  ]

private def Z : Matrix (Fin 1) (Fin 1) ℤ := ofRows #[
    #[-54395550]
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- The cokernel of the displayed divisor matrix, certified by the four integral identities. -/
noncomputable def integerQuotientEquiv :
    ((Fin 9 → ℤ) ⧸ divisorMatrix.mulVecLin.toAddMonoidHom.range) ≃+ (∀ j, ZMod (moduli j)) :=
  equivOfRelations divisorMatrix moduli C L Q B W Z (eq_of_tableEq (by decide +kernel))
    (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel))

end OggCES.J1.Cuspidal.Smith19
