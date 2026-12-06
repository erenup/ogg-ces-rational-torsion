import OggCES.IntegerCokernelCertificate

/-! # An integral certificate for the full Bernoulli matrix at level 25

Rows are indexed by cusp codes 0,2,…,12 and columns by the basis exponents
1,…,12. The four matrix identities below are checked using integer
arithmetic in the Lean kernel.
-/

namespace OggCES.J1.Cuspidal.Smith25
open OggCES.IntegerCokernel Matrix

def moduli : Fin 1 → ℕ := ![227555]

def divisorMatrix : Matrix (Fin 12) (Fin 12) ℤ := ofRows #[
    #[25, -19, -9, -20, -2, -5, -4, -24, -15, -2, -10, -14],
    #[349, -266, -127, -281, -30, -72, -58, -337, -211, -29, -140, -195],
    #[229, -175, -84, -185, -20, -47, -37, -219, -137, -19, -93, -130],
    #[121, -93, -45, -98, -10, -23, -19, -117, -74, -11, -49, -67],
    #[5, -4, -2, -4, 0, -1, -1, -5, -3, 0, -2, -3],
    #[-59, 44, 21, 49, 5, 11, 9, 58, 36, 4, 23, 34],
    #[-131, 99, 48, 106, 10, 26, 23, 126, 78, 11, 54, 73],
    #[-191, 145, 71, 153, 15, 40, 31, 183, 116, 16, 76, 108],
    #[-239, 182, 88, 191, 20, 49, 38, 231, 144, 19, 98, 134],
    #[-55, 42, 20, 44, 5, 11, 9, 53, 33, 5, 22, 31],
    #[-299, 229, 108, 240, 25, 60, 50, 287, 182, 24, 121, 168],
    #[-311, 239, 112, 251, 25, 64, 50, 300, 187, 26, 125, 175]
  ]

private def C : Matrix (Fin 1) (Fin 12) ℤ := ofRows #[
    #[-48800, -34724, -64214, 23045, -19520, 9785, -21939, 96476, -66810, -65031, 9580, 1]
  ]

private def L : Matrix (Fin 12) (Fin 1) ℤ := ofRows #[
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[0],
    #[1]
  ]

private def Q : Matrix (Fin 12) (Fin 12) ℤ := ofRows #[
    #[11697, 8319, 15384, -5521, 4676, -2344, 5256, -23113, 16006, 15580, -2295, 0],
    #[3515, 2501, 4625, -1660, 1405, -705, 1580, -6949, 4812, 4684, -690, 0],
    #[-9985, -7105, -13139, 4715, -3995, 2002, -4489, 19740, -13670, -13306, 1960, 0],
    #[2425, 1725, 3190, -1145, 970, -486, 1090, -4793, 3319, 3230, -476, 0],
    #[-9760, -6945, -12843, 4609, -3904, 1957, -4388, 19295, -13362, -13006, 1916, 0],
    #[6185, 4400, 8137, -2920, 2474, -1240, 2780, -12225, 8466, 8240, -1214, 0],
    #[-3605, -2566, -4745, 1703, -1443, 723, -1621, 7129, -4937, -4805, 708, 0],
    #[4815, 3425, 6334, -2273, 1925, -965, 2164, -9516, 6590, 6415, -945, 0],
    #[925, 657, 1215, -436, 370, -185, 415, -1825, 1264, 1230, -181, 0],
    #[9762, 6945, 12843, -4609, 3905, -1957, 4388, -19295, 13362, 13007, -1916, 0],
    #[4735, 3368, 6228, -2235, 1894, -949, 2128, -9357, 6480, 6307, -929, 0],
    #[5265, 3745, 6925, -2485, 2105, -1055, 2366, -10404, 7205, 7014, -1033, 0]
  ]

private def B : Matrix (Fin 12) (Fin 1) ℤ := ofRows #[
    #[54516],
    #[16390],
    #[-46560],
    #[11305],
    #[-45511],
    #[28835],
    #[-16815],
    #[22445],
    #[4305],
    #[45511],
    #[22070],
    #[24540]
  ]

private def W : Matrix (Fin 1) (Fin 12) ℤ := ofRows #[
    #[-109, 83, 40, 88, 9, 23, 18, 104, 66, 9, 43, 62]
  ]

private def Z : Matrix (Fin 1) (Fin 1) ℤ := ofRows #[
    #[0]
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- The cokernel of the displayed divisor matrix, certified by the four integral identities. -/
noncomputable def integerQuotientEquiv :
    ((Fin 12 → ℤ) ⧸ divisorMatrix.mulVecLin.toAddMonoidHom.range) ≃+ (∀ j, ZMod (moduli j)) :=
  equivOfRelations divisorMatrix moduli C L Q B W Z (eq_of_tableEq (by decide +kernel))
    (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel))

end OggCES.J1.Cuspidal.Smith25
