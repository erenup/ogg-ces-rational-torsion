import OggCES.CubicRationalFactors
import OggCES.AtkinLehnerMatrix

/-! # Fourier-tower embeddings for the norm along the dilation projection

The translated branches are represented by powers of T. At a prime of
multiplicity one, the additional branch has upper left entry zero modulo r. -/

noncomputable section
namespace OggCES.J0.ParabolicNorm
open IntegralFourier CongruenceFourier CubicCharacter CongruenceSubgroup
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

def embed {N : ℕ} (hn : 0 < N) : GlobalTate.field ℚ N hn.ne' →+* tower :=
  (fieldEmbedding N).comp (Degeneracy.fourierEquiv hn.ne').symm.toRingHom

def branch {M r : ℕ} (hm : 0 < M) (hr : 0 < r) (g : SL(2,ℤ)) :
    GlobalTate.field ℚ (r*M) (Nat.mul_pos hr hm).ne' →+* tower :=
  (modularSlash g).toRingHom.comp ((towerDivide hr).comp (embed (Nat.mul_pos hr hm)))

theorem branch_restrict {M r : ℕ} (hm : 0 < M) (hr : 0 < r) {g : SL(2,ℤ)} (hg : g ∈ Gamma0 M) :
    (branch hm hr g).comp (Degeneracy.inclusion hm.ne' (Nat.mul_pos hr hm).ne' hr.ne' (dvd_refl (r*M))) =
      embed hm := by
  apply RingHom.ext
  intro z
  obtain ⟨v,rfl⟩ := (Degeneracy.fourierEquiv hm.ne').surjective z
  have lift := Degeneracy.inclusion_function hm.ne' (Nat.mul_pos hr hm).ne' hr.ne' (dvd_refl (r*M)) v
  change modularSlash g (towerDivide hr (fieldEmbedding (r*M) ((Degeneracy.fourierEquiv _).symm _))) =
    fieldEmbedding M ((Degeneracy.fourierEquiv _).symm _)
  rw [show Degeneracy.inclusion hm.ne' (Nat.mul_pos hr hm).ne' hr.ne' (dvd_refl (r*M))
      (Degeneracy.fourierEquiv hm.ne' v) = Degeneracy.fourierEquiv _ (degeneracy hr.ne' (dvd_refl (r*M)) v) from lift,
    RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  change modularSlash g (towerDivide hr (rationalFixedEmbedding _ _).val) = _
  rw [divide_degeneracy]
  exact (rationalFixedEmbedding M v).property g hg

private theorem divided_j {r : ℕ} (hr : 0 < r) :
    towerDivide hr jValue = modularSlash S⁻¹ (dilatedJGenerator r hr).value := by
  have scale : towerMultiply hr jValue = (dilatedJGenerator r hr).value := by
    rw [show jValue = (dilatedJGenerator 1 one_pos).value from rfl,towerMultiply_generator]
    apply TowerGenerator.value_eq_of_function_eq
    rw [TowerGenerator.multiply_function]
    funext z
    change analyticJ (dilatePoint 1 one_pos (dilatePoint r hr z)) = analyticJ (dilatePoint r hr z)
    congr 1
    exact UpperHalfPlane.ext (by simp [dilatePoint])
  have fixed : modularSlash S jValue = jValue :=
    (dilatedJ_fixed_iff one_pos S).2 (GoodHecke.lower_iff.mpr (by simp))
  change modularSlash S (towerDivide hr (modularSlash S jValue)) = _ at scale
  rw [fixed] at scale
  rw [← scale,← modularSlash_mul,mul_inv_cancel,modularSlash_one]

theorem upper_of_branch_eq {M r : ℕ} (hm : 0 < M) (hr : 0 < r) {g h : SL(2,ℤ)}
    (eqn : branch hm hr g = branch hm hr h) : ((g*h⁻¹).val 0 1 : ZMod r) = 0 := by
  let N := r*M
  let iso := Degeneracy.fourierEquiv (Nat.mul_pos hr hm).ne'
  have en := RingHom.congr_fun eqn (iso (rationalJ N))
  change modularSlash g (towerDivide hr (fieldEmbedding N (iso.symm (iso _)))) =
    modularSlash h (towerDivide hr (fieldEmbedding N (iso.symm (iso _)))) at en
  rw [iso.symm_apply_apply,embedding_j] at en
  have fix : modularSlash (g*h⁻¹) (towerDivide hr jValue) = towerDivide hr jValue := by
    rw [modularSlash_mul,en,← modularSlash_mul,mul_inv_cancel,modularSlash_one]
  rw [divided_j hr] at fix
  have conj := congrArg (modularSlash S) fix
  simp only [← modularSlash_mul,inv_mul_cancel,modularSlash_one] at conj
  have entry := Gamma0_mem.mp ((dilatedJ_fixed_iff hr _).mp conj)
  have formula (a : SL(2,ℤ)) : (S⁻¹*a*S).val 1 0 = -a.val 0 1 := by
    change ((S⁻¹.val * a.val) * S.val) 1 0 = _
    have si : S⁻¹.val = (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) := by decide
    rw [si,coe_S]
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  change (((S⁻¹*(g*h⁻¹)*S).val 1 0 : ℤ) : ZMod r) = 0 at entry
  simpa only [formula,Int.cast_neg,neg_eq_zero] using entry

def translated {r : ℕ} (i : ZMod r) : SL(2,ℤ) := T ^ (i.val : ℤ)

theorem translated_mem {r : ℕ} (M : ℕ) (i : ZMod r) : translated i ∈ Gamma0 M :=
  (Gamma0 M).zpow_mem (GoodHecke.lower_iff.mpr (by simp [coe_T])) _

theorem translated_injective {M r : ℕ} (hm : 0 < M) (hr : 0 < r) :
    Function.Injective (fun i : ZMod r ↦ branch hm hr (translated i)) := by
  intro i j eqn
  have up := upper_of_branch_eq hm hr eqn
  change (((translated i).val * (translated j)⁻¹.val) 0 1 : ZMod r) = 0 at up
  let _ : NeZero r := ⟨hr.ne'⟩
  have entries (s : ZMod r) : (translated s).val = !![1,(s.val:ℤ);0,1] := coe_T_zpow _
  have invj : (translated j)⁻¹.val = !![1,-(j.val:ℤ);0,1] := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    change !![(translated j).val 1 1,-(translated j).val 0 1;-(translated j).val 1 0,(translated j).val 0 0] = _
    rw [entries]
    simp
  rw [entries,invj] at up
  have diff : -j+i = 0 := by simpa [Matrix.mul_apply,Fin.sum_univ_two] using up
  linear_combination diff

def exceptional {M r : ℕ} [Fact r.Prime] (cop : r.Coprime M) : SL(2,ℤ) := (AtkinLehner.matrix cop)⁻¹

theorem exceptional_mem {M r : ℕ} [Fact r.Prime] (cop : r.Coprime M) :
    exceptional cop ∈ Gamma0 M := by
  apply (Gamma0 M).inv_mem
  exact GoodHecke.lower_iff.mpr (dvd_refl _)

def representative {M r : ℕ} [Fact r.Prime] (cop : r.Coprime M) : Option (ZMod r) → SL(2,ℤ)
  | none => exceptional cop
  | some i => translated i

theorem representative_mem {M r : ℕ} [Fact r.Prime] (cop : r.Coprime M) (i : Option (ZMod r)) :
    representative cop i ∈ Gamma0 M := by
  cases i with
  | none => exact exceptional_mem cop
  | some j => exact translated_mem M j

theorem good_injective {M r : ℕ} [Fact r.Prime] (hm : 0 < M) (cop : r.Coprime M) :
    Function.Injective (fun i : Option (ZMod r) ↦ branch hm (Fact.out : r.Prime).pos (representative cop i)) := by
  let hr := (Fact.out : r.Prime).pos
  have ne (i : ZMod r) : branch hm hr (exceptional cop) ≠ branch hm hr (translated i) := by
    intro e
    have up := upper_of_branch_eq hm hr e
    change ((((AtkinLehner.matrix cop)⁻¹.val * (translated i)⁻¹.val) 0 1 : ℤ) : ZMod r) = 0 at up
    rw [(Matrix.two_mul_expl _ _).2.1,SpecialLinearGroup.SL2_inv_expl,SpecialLinearGroup.SL2_inv_expl] at up
    have zero : ((AtkinLehner.bezoutLeft cop : ℤ) : ZMod r) = 0 := by
      simpa [AtkinLehner.matrix,translated,coe_T_zpow] using up
    have dz : (r:ℤ)*AtkinLehner.bezoutRight cop - (M:ℤ)*AtkinLehner.bezoutLeft cop = 1 := (GoodHecke.bezout cop).property
    have det := congrArg (Int.castRingHom (ZMod r)) dz
    simp [zero] at det
  rintro (_|i) (_|j) eqn
  · rfl
  · exact (ne j eqn).elim
  · exact (ne i eqn.symm).elim
  · exact congrArg some (translated_injective hm hr eqn)

end OggCES.J0.ParabolicNorm
