import OggCES.AtkinLehnerMatrix

/-! The partial Atkin–Lehner involution on the actual rational function field. -/

section
noncomputable section

namespace OggCES.J0.AtkinLehner

open UpperHalfPlane Filter Function HeckeBranches Polynomial
open scoped MatrixGroups Topology Polynomial

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N) (cop : r.Coprime N)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))
local notation "B" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

def rCoord : B := ⟨GlobalTate.jN ℚ r (hp).ne_zero,JFourier.intermediate_j_mem _ (hb).ne' (hp).ne_zero (dvd_mul_right r N)⟩
def nCoord : B := ⟨GlobalTate.jN ℚ N hn.ne',JFourier.intermediate_j_mem _ (hb).ne' hn.ne' (dvd_mul_left N r)⟩

theorem scale_inj : Injective (fun w : ℂ ↦ (r:ℂ)*w) :=
  fun _ _ e ↦ mul_left_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast (hp).ne_zero) e

def germ (z : ℍ) : B →+* DiscCenter.germs (z:ℂ) :=
  let h := BadHecke.changeParameter (z:ℂ) (fun w : ℂ ↦ (r:ℂ)*w) (by fun_prop) (scale_inj (r:=r))
  h.comp (rational hb (dilatePoint r (hp).pos z) (matrix cop))

theorem germ_value (z : ℍ) (x : B) (f : ℍ → ℂ)
    (h : (rational hb (dilatePoint r (hp).pos z) (matrix cop) x).val =
      ((f ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (dilatePoint r (hp).pos z : ℂ)) ℂ)) :
    (germ hn cop z x).val =
      ((fun w : ℂ ↦ f (dilatePoint r (hp).pos (ofComplex w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  change (rational hb _ _ x).val.compTendsto (fun w : ℂ ↦ (r:ℂ)*w)
    (BadHecke.parameter_tendsto _ _ (by fun_prop) (scale_inj (r:=r))) = _
  rw [h]
  change ((fun w : ℂ ↦ f (ofComplex ((r:ℂ)*w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) = _
  apply Germ.coe_eq.mpr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw
  have eq : (r:ℂ)*w = (dilatePoint r (hp).pos (ofComplex w):ℂ) := by
    change _ = (r:ℂ)*(ofComplex w:ℂ)
    rw [ofComplex_apply_of_im_pos (show 0<w.im from hw)]
  change f (ofComplex ((r:ℂ)*w)) = _
  rw [eq,ofComplex_apply]

theorem germ_first (z : ℍ) : germ hn cop z (first hb) = rational hb z 1 (rCoord hn) := by
  apply Subtype.ext
  rw [germ_value hn cop z _ analyticJ (first_germ _ _ _)]
  simp only [rCoord,intermediate_germ hb z 1 (hp).pos (dvd_mul_right r N),one_smul]

theorem germ_second (z : ℍ) : germ hn cop z (second hb) = rational hb z 1 (nCoord hn) := by
  apply Subtype.ext
  rw [germ_value hn cop z _ (fun w ↦ analyticJ (dilatePoint (r*N) hb ((matrix cop) • w))) (second_germ _ _ _)]
  simp only [nCoord,intermediate_germ hb z 1 hn (dvd_mul_left N r),one_smul]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
  exact funext fun w ↦ second_value hn cop _

theorem germ_r (z : ℍ) : germ hn cop z (rCoord hn) = rational hb z 1 (first hb) := by
  apply Subtype.ext
  unfold rCoord
  rw [germ_value hn cop z _ (fun w ↦ analyticJ (dilatePoint r (hp).pos ((matrix cop) • w)))
    (intermediate_germ hb _ _ (hp).pos (dvd_mul_right r N)),first_germ]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
  exact funext fun w ↦ r_value cop _

theorem germ_n (z : ℍ) : germ hn cop z (nCoord hn) = rational hb z 1 (second hb) := by
  apply Subtype.ext
  unfold nCoord
  rw [germ_value hn cop z _ (fun w ↦ analyticJ (dilatePoint N hn ((matrix cop) • w)))
    (intermediate_germ hb _ _ hn (dvd_mul_left N r)),second_germ]
  simp only [one_smul]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
  exact funext fun w ↦ n_value hn cop _

def swapped : ℚ[X][X] →+* B :=
  eval₂RingHom (eval₂RingHom (Rat.castHom B) (rCoord hn)) (nCoord hn)

theorem preimage (z : ℍ) (x : B) : ∃ y : B, rational hb z 1 y = germ hn cop z x := by
  have ident : (germ hn cop z).comp (polynomialValue hb) = (rational hb z 1).comp (swapped hn) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      simpa only [RingHom.comp_apply,polynomialValue,swapped,coe_eval₂RingHom,eval₂_C,eval₂_X] using germ_first hn cop z
    · simpa only [RingHom.comp_apply,polynomialValue,swapped,coe_eval₂RingHom,eval₂_X] using germ_second hn cop z
  obtain ⟨P,Q,_,e⟩ := rational_expression hb x
  refine ⟨swapped hn P / swapped hn Q,?_⟩
  rw [← e,map_div₀,map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun ident P).symm (RingHom.congr_fun ident Q).symm

def transform : B →+* B :=
  let z : ℍ := ⟨Complex.I,by simp⟩
  { toFun := fun x ↦ (preimage hn cop z x).choose
    map_zero' := (rational hb z 1).injective (by rw [(preimage hn cop z 0).choose_spec,map_zero,map_zero])
    map_one' := (rational hb z 1).injective (by rw [(preimage hn cop z 1).choose_spec,map_one,map_one])
    map_add' := fun x y ↦ (rational hb z 1).injective (by rw [(preimage hn cop z (x+y)).choose_spec,map_add,map_add,
      (preimage hn cop z x).choose_spec,(preimage hn cop z y).choose_spec])
    map_mul' := fun x y ↦ (rational hb z 1).injective (by rw [(preimage hn cop z (x*y)).choose_spec,map_mul,map_mul,
      (preimage hn cop z x).choose_spec,(preimage hn cop z y).choose_spec]) }

theorem transform_of_germ (x y : B) (h : ∀ z : ℍ, germ hn cop z x = rational hb z 1 y) :
    transform hn cop x = y :=
  let z : ℍ := ⟨Complex.I,by simp⟩
  (rational hb z 1).injective ((preimage hn cop z x).choose_spec.trans (h z))

theorem transform_first : transform hn cop (first hb) = rCoord hn := transform_of_germ _ _ _ _ (germ_first hn cop)
theorem transform_second : transform hn cop (second hb) = nCoord hn := transform_of_germ _ _ _ _ (germ_second hn cop)
theorem transform_r : transform hn cop (rCoord hn) = first hb := transform_of_germ _ _ _ _ (germ_r hn cop)
theorem transform_n : transform hn cop (nCoord hn) = second hb := transform_of_germ _ _ _ _ (germ_n hn cop)

def involution : B ≃+* B :=
  let f := transform hn cop
  have e : f.comp f = RingHom.id B := field_ext hb _ _
    (by simp only [f,RingHom.comp_apply,transform_first,transform_r,RingHom.id_apply])
    (by simp only [f,RingHom.comp_apply,transform_second,transform_n,RingHom.id_apply])
  { f with invFun := f, left_inv := RingHom.congr_fun e, right_inv := RingHom.congr_fun e }

end OggCES.J0.AtkinLehner
