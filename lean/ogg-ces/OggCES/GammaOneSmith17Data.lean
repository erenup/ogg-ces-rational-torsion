import OggCES.IntegerCokernelCertificate

/-! # An integral certificate for the full Bernoulli matrix at level 17

Rows are indexed by cusp codes 0,2,…,8 and columns by the basis exponents
1,…,8. The four matrix identities below are checked using integer
arithmetic in the Lean kernel.
-/

namespace OggCES.J1.Cuspidal.Smith17
open OggCES.IntegerCokernel Matrix

set_option maxHeartbeats 2000000

def moduli : Fin 1 → ℕ := ![584]

def divisorMatrix : Matrix (Fin 8) (Fin 8) ℤ := ofRows #[
    #[17, -13, -12, -14, -2, -10, -4, -1],
    #[109, -84, -78, -91, -14, -65, -26, -6],
    #[37, -29, -27, -31, -4, -21, -9, -3],
    #[-23, 17, 16, 20, 3, 13, 5, 2],
    #[-71, 54, 51, 59, 8, 42, 18, 4],
    #[-107, 82, 77, 88, 13, 64, 25, 7],
    #[-131, 101, 93, 108, 17, 77, 32, 8],
    #[-143, 111, 101, 119, 17, 85, 34, 9]
  ]

private def C : Matrix (Fin 1) (Fin 8) ℤ := ofRows #[
    #[-160, -210, 55, 252, 51, 253, 145, 170]
  ]

private def L : Matrix (Fin 8) (Fin 1) ℤ := ofRows #[
    #[-88500400],
    #[-566402560],
    #[-191160864],
    #[120360544],
    #[-192045868],
    #[-192045868],
    #[868568211],
    #[1864905715]
  ]

private def Q : Matrix (Fin 8) (Fin 8) ℤ := ofRows #[
    #[28886530593, 37913571397, -9929744890, -45496285677, -9207581625, -45676826493, -26178418346, -30691938750],
    #[89629159400, 117638271712, -30810023544, -141165926055, -28569294559, -141726108301, -81226425706, -95230981862],
    #[-89879994817, -117967493198, 30896248218, 141560991837, 28649248348, 142122741805, 81453745303, 95497494493],
    #[29893917994, 39235767365, -10276034310, -47082920838, -9528686360, -47269757826, -27091363181, -31762287867],
    #[68777419, 90270360, -23642237, -108324432, -21922802, -108754291, -62329534, -73076006],
    #[-4045703, -5309989, 1390712, 6371987, 1289569, 6397273, 3666421, 4298563],
    #[-11, -18, 5, 22, 5, 22, 13, 15],
    #[4, 1, 0, 0, 0, 0, 0, 0]
  ]

private def B : Matrix (Fin 8) (Fin 1) ℤ := ofRows #[
    #[105435836648],
    #[327146431809],
    #[-328061981083],
    #[109112800673],
    #[251037573],
    #[-14766827],
    #[-51],
    #[1]
  ]

private def W : Matrix (Fin 1) (Fin 8) ℤ := ofRows #[
    #[-177, 136, 126, 147, 22, 105, 42, 11]
  ]

private def Z : Matrix (Fin 1) (Fin 1) ℤ := ofRows #[
    #[920404160]
  ]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- The cokernel of the displayed divisor matrix, certified by the four integral identities. -/
noncomputable def integerQuotientEquiv :
    ((Fin 8 → ℤ) ⧸ divisorMatrix.mulVecLin.toAddMonoidHom.range) ≃+ (∀ j, ZMod (moduli j)) :=
  equivOfRelations divisorMatrix moduli C L Q B W Z (eq_of_tableEq (by decide +kernel))
    (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel)) (eq_of_tableEq (by decide +kernel))

end OggCES.J1.Cuspidal.Smith17
