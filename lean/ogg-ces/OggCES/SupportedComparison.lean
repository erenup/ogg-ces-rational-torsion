import OggCES.CongruenceRoot
import OggCES.SupportedDescent

/-! # Supported-pattern descent across rational levels

The lower and upper towers may use different coefficient extensions. A
congruence coordinate change need only send the quotient x/a to the
function f/pull(a). A root in the lower tower can then be transported
and normalized in the upper one.
-/

section
noncomputable section

namespace OggCES.J0.LargePrime

open KummerGalois

variable {F F' Y : Type*} [AddCommGroup F] [AddCommGroup F'] [AddCommGroup Y]

structure SupportedComparison (ℓ : ℕ) (v : F →+ Y) (pat : F →+ (ℕ → ZMod ℓ))
    (pull : F' →+ F) (f : F) where
  cover : SupportedCover ℓ
  lowerFunctions : Additive cover.Kˣ ≃+ F'
  upper : ∀ a : cover.Kˣ, CongruenceModel ℓ v (f - pull (lowerFunctions (Additive.ofMul a)))
  changeVariable : ∀ a : cover.Kˣ, cover.L →+* (upper a).L
  compare : ∀ a : cover.Kˣ, Units.map (changeVariable a).toMonoidHom (cover.x / cover.incl a) =
    (upper a).image
  constant_pattern : ∀ a, pat (upper a).rationalConstant = 0

/-- The rational lower factor, the rational constant and the ℓth power all
come from descent in the two towers. -/
theorem SupportedComparison.factorization {ℓ : ℕ} {v : F →+ Y} {pat : F →+ (ℕ → ZMod ℓ)}
    {pull : F' →+ F} {f : F} (S : SupportedComparison ℓ v pat pull f) (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    ∃ (g : F') (c h : F), v c = 0 ∧ pat c = 0 ∧ f = c + pull g + ℓ • h := by
  obtain ⟨a,k,hk⟩ := S.cover.quotient_root hp h5
  let j := Units.map (S.changeVariable a).toMonoidHom
  have root : (j k)^ℓ = (S.upper a).image := by rw [← map_pow, hk]; exact S.compare a
  obtain ⟨h,he⟩ := (S.upper a).factorization hp h5 (j k) root
  refine ⟨S.lowerFunctions (Additive.ofMul a), _, h, (S.upper a).constantDiv (S.upper a).c,
    S.constant_pattern a, ?_⟩
  rw [sub_eq_iff_eq_add] at he
  exact he.trans (add_right_comm ..)

end OggCES.J0.LargePrime
