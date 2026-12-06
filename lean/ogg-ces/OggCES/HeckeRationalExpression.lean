import OggCES.HeckeNormBranches

/-! Bivariate rational expressions for the analytic Hecke product. -/

section
noncomputable section

namespace OggCES.J0.HeckeBranches

open Function Filter UpperHalfPlane Polynomial
open scoped MatrixGroups Topology Polynomial

attribute [local instance] FourierBaseChange.planeAlgebra GlobalTate.polyAlg

variable {N : ℕ} (hn : 0 < N)

local notation "K" => GlobalTate.field ℚ N hn.ne'

def polynomialValue : ℚ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (Rat.castHom K) (first hn)) (second hn)

theorem polynomial_series (P : ℚ[X][X]) :
    (polynomialValue hn P).val = LaurentDescent.eval₂vars (GlobalTate.j ℚ) (GlobalTate.jN ℚ N hn.ne') P := by
  let co := Degeneracy.laurent hn.ne'
  change co (P.eval₂ _ _) = P.eval₂ _ _
  rw [hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  simp only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X]
  exact GlobalTate.polynomialBase_X ℚ N hn.ne'

theorem rational_expression (x : K) : ∃ P Q : ℚ[X][X], polynomialValue hn Q ≠ 0 ∧
    polynomialValue hn P / polynomialValue hn Q = x := by
  let A := FourierBaseChange.plane ℚ N hn.ne'
  let := FourierBaseChange.plane_fractionField ℚ N hn.ne'
  obtain ⟨a,b,nb,e⟩ := IsFractionRing.div_surjective A x
  obtain ⟨P,hp⟩ := LaurentDescent.polynomial_range a.property
  obtain ⟨Q,hq⟩ := LaurentDescent.polynomial_range b.property
  have p : polynomialValue hn P = algebraMap A K a := Subtype.ext ((polynomial_series hn P).trans hp)
  have q : polynomialValue hn Q = algebraMap A K b := Subtype.ext ((polynomial_series hn Q).trans hq)
  refine ⟨P,Q,?_,by rwa [p,q]⟩
  rw [q]
  exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp nb)

def evaluateAt (a b : ℂ) := eval₂RingHom (eval₂RingHom (Rat.castHom ℂ) a) b

def functionValue (P : ℚ[X][X]) (w : ℍ) : ℂ :=
  evaluateAt (analyticJ w) (analyticJ (dilatePoint N hn w)) P

theorem functionValue_invariant (P : ℚ[X][X]) (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N) (w : ℍ) :
    functionValue hn P (g • w) = functionValue hn P w := by
  simp only [functionValue,analyticJ_invariant,analyticJ_dilate_invariant hn hg]

/-- Polynomial evaluation commutes with both germ coordinates. -/
theorem evaluate_germ (z : ℍ) (h : K →+* DiscCenter.germs (z:ℂ)) (A B : ℂ → ℂ)
    (eqA : (h (first hn)).val = (A : Germ (𝓝[≠] (z:ℂ)) ℂ))
    (eqB : (h (second hn)).val = (B : Germ (𝓝[≠] (z:ℂ)) ℂ)) (P : ℚ[X][X]) :
    (h (polynomialValue hn P)).val = ((fun x ↦ evaluateAt (A x) (B x) P) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  let ev : ℚ[X][X] →+* (ℂ → ℂ) := RingHom.pi fun x ↦ evaluateAt (A x) (B x)
  let F := (DiscCenter.germs (z:ℂ)).subtype.comp (h.comp (polynomialValue hn))
  let G := (Germ.coeRingHom (𝓝[≠] (z:ℂ))).comp ev
  have eq : F = G := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      have e1 : polynomialValue hn (C X) = first hn := by simp [polynomialValue]
      have e2 : ev (C X) = A := by funext x; simp [ev,evaluateAt]
      change (h (polynomialValue hn (C X))).val = ((ev (C X)) : Germ (𝓝[≠] (z:ℂ)) ℂ)
      rw [e1,e2,eqA]
    · have e1 : polynomialValue hn X = second hn := by simp [polynomialValue]
      have e2 : ev X = B := by funext x; simp [ev,evaluateAt]
      change (h (polynomialValue hn X)).val = ((ev X) : Germ (𝓝[≠] (z:ℂ)) ℂ)
      rw [e1,e2,eqB]
  exact RingHom.congr_fun eq P

theorem value_div {z : ℂ} {a b : DiscCenter.germs z} (nb : b ≠ 0) (F G : ℂ → ℂ)
    (ha : a.val = (F : Germ (𝓝[≠] z) ℂ)) (hb : b.val = (G : Germ (𝓝[≠] z) ℂ)) :
    (a/b).val = ((F/G : ℂ → ℂ) : Germ (𝓝[≠] z) ℂ) := by
  obtain ⟨H,_,rep⟩ := (b⁻¹).property
  have inv := congrArg Subtype.val (mul_inv_cancel₀ nb)
  change b.val * (b⁻¹).val = 1 at inv
  rw [hb,← rep] at inv
  have ev : (G*H : ℂ → ℂ) =ᶠ[𝓝[≠] z] 1 := Germ.coe_eq.mp inv
  change a.val * (b⁻¹).val = _
  rw [ha,← rep]
  apply Germ.coe_eq.mpr
  filter_upwards [ev] with w hw
  change G w * H w = 1 at hw
  change F w * H w = F w / G w
  rw [div_eq_mul_inv,eq_inv_of_mul_eq_one_left hw,inv_inv]

section Good

variable {r : ℕ} [Fact r.Prime] (cop : r.Coprime N) (z : ℍ)

local notation "big" => (level_pos r hn)
local notation "dr" => (Fact.out (p := Nat.Prime r))

def argument (r : ℕ) [Fact r.Prime] (s : Option (ZMod r)) (w : ℍ) : ℍ :=
  s.elim (dilatePoint r (Fact.out : r.Prime).pos w)
    (fun j ↦ GoodHecke.divided r (Fact.out : r.Prime).pos j.val w)

private theorem transform_value (s : Option (ZMod r)) (w : ℍ) (f : ℍ → ℂ)
    (inv : ∀ a ∈ CongruenceSubgroup.Gamma0 N, ∀ v, f (a • v) = f v) :
    f (dilatePoint r (dr).pos ((GoodHecke.representative cop s).val • w)) = f (argument r s w) := by
  cases s with
  | none => change f (dilatePoint r _ ((1 : SL(2,ℤ)) • w)) = _; rw [one_smul]; rfl
  | some j => exact GoodHecke.translated_term cop j w f inv

private theorem dilate_twice (w : ℍ) :
    dilatePoint (r*N) big w = dilatePoint N hn (dilatePoint r (dr).pos w) := by
  apply UpperHalfPlane.ext
  change (((r*N : ℕ) : ℂ)*w) = N*(r*(w : ℂ))
  push_cast
  ring

def translatedHom (s : Option (ZMod r)) : K →+* DiscCenter.germs (z:ℂ) :=
  (branch hn z cop s).comp (Degeneracy.inclusion hn.ne' (big).ne' (dr).ne_zero (dvd_refl (r*N)))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem translated_polynomial (s : Option (ZMod r)) (P : ℚ[X][X]) :
    (translatedHom hn cop z s (polynomialValue hn P)).val =
      ((fun w : ℂ ↦ functionValue hn P (argument r s (ofComplex w))) : Germ (𝓝[≠] (z : ℂ)) ℂ) := by
  let u := GoodHecke.representative cop s
  apply evaluate_germ hn z (translatedHom hn cop z s) (fun w ↦ analyticJ (argument r s (ofComplex w)))
    (fun w ↦ analyticJ (dilatePoint N hn (argument r s (ofComplex w))))
  · have e : Degeneracy.inclusion hn.ne' (big).ne' (dr).ne_zero (dvd_refl (r*N)) (first hn) =
        ⟨_,JFourier.intermediate_j_mem (r*N) (big).ne' (dr).ne_zero (dvd_mul_right r N)⟩ :=
      Subtype.ext (Degeneracy.inclusion_X _ _ _ _)
    simp only [translatedHom,RingHom.comp_apply,branch,e]
    rw [intermediate_germ big z u.val (Fact.out : r.Prime).pos (dvd_mul_right r N)]
    apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z : ℂ)) ℂ))
    exact funext fun w ↦ transform_value cop s (ofComplex w) analyticJ (fun a _ v ↦ analyticJ_invariant a v)
  · let jN : IntegralFourier.jField N := ⟨_,IntegralFourier.jField_generator hn.ne' (dvd_refl N)⟩
    have hj : second hn = FourierDivisor.function hn.ne' jN := rfl
    have e : Degeneracy.inclusion hn.ne' (big).ne' (dr).ne_zero (dvd_refl (r*N)) (second hn) = second big := by
      rw [hj,Degeneracy.inclusion_function]
      apply Subtype.ext
      change (JFourier.asLaurent ℚ) (IntegralFourier.substitute r _ (IntegralFourier.substitute N _ IntegralFourier.j)) = _
      rw [IntegralFourier.substitute_mul]; rfl
    simp only [translatedHom,RingHom.comp_apply,branch,e]
    rw [second_germ]
    apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z : ℂ)) ℂ))
    funext w
    rw [dilate_twice hn]
    exact transform_value cop s (ofComplex w) (analyticJ ∘ dilatePoint N hn)
      (fun _ h _ ↦ analyticJ_dilate_invariant hn h _)

include cop in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- Every arithmetic Fourier function has an actual invariant meromorphic
representative whose Hecke norm is the usual product at rz and (z+j)/r. -/
theorem classical_product [NeZero N] (u : IntegralFourier.Functions N) :
    ∃ F : ℍ → ℂ, (∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ w : ℍ, F (g • w) = F w) ∧
      ∀ w : ℍ, (rational hn w 1 (FourierDivisor.function hn.ne' u.toMul.val)).val =
        ((F ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) ∧
      (rational hn w 1 (FourierDivisor.function hn.ne'
        (AffineHecke.onFunctions N r hn.ne' (dr).ne_zero u).toMul.val)).val =
        ((fun q : ℂ ↦ F (dilatePoint r (dr).pos (ofComplex q)) *
          ∏ j : ZMod r, F (GoodHecke.divided r (dr).pos j.val (ofComplex q))) :
          Germ (𝓝[≠] (w:ℂ)) ℂ) := by
  classical
  let x := FourierDivisor.function hn.ne' u.toMul.val
  obtain ⟨P,Q,nq,e⟩ := rational_expression hn x
  let F := functionValue hn P / functionValue hn Q
  refine ⟨F,fun g hg w ↦ congrArg₂ (· / ·) (functionValue_invariant hn P g hg w)
    (functionValue_invariant hn Q g hg w),fun w ↦ ?_⟩
  have orig (A : ℚ[X][X]) : (rational hn w 1 (polynomialValue hn A)).val =
      ((functionValue hn A ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) := by
    apply evaluate_germ hn w
    · exact first_germ hn w 1
    · simpa only [one_smul] using second_germ hn w 1
  constructor
  · change (rational hn w 1 x).val = _
    rw [← e,map_div₀]
    exact value_div ((_root_.map_ne_zero _).mpr nq) _ _ (orig P) (orig Q)
  · have translated (s : Option (ZMod r)) : (translatedHom hn cop w s x).val =
        ((fun t : ℂ ↦ F (argument r s (ofComplex t))) : Germ (𝓝[≠] (w:ℂ)) ℂ) := by
      rw [← e,map_div₀]
      exact value_div ((_root_.map_ne_zero _).mpr nq) _ _ (translated_polynomial hn cop w s P)
        (translated_polynomial hn cop w s Q)
    rw [hecke_product hn cop w]
    let f (s : Option (ZMod r)) (t : ℂ) := F (argument r s (ofComplex t))
    calc
      _ = ∏ s, (translatedHom hn cop w s x).val := by
        exact map_prod (DiscCenter.germs (w:ℂ)).subtype (fun s ↦ translatedHom hn cop w s x) Finset.univ
      _ = ∏ s, (f s : Germ (𝓝[≠] (w:ℂ)) ℂ) := Finset.prod_congr rfl (fun s _ ↦ translated s)
      _ = ((∏ s, f s : ℂ → ℂ) : Germ (𝓝[≠] (w:ℂ)) ℂ) := (map_prod (Germ.coeRingHom _) _ _).symm
      _ = _ := by
        apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (w:ℂ)) ℂ))
        funext t
        simp only [Finset.prod_apply,Fintype.prod_option]
        rfl

end Good

end OggCES.J0.HeckeBranches
