module
public import OggCES.EtaWeightModularity

/-! Passage from conjugate realizations in weight zero to conjugate
realizations in every integral weight, at the original Fourier width. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.EtaWeight
open UpperHalfPlane Function Filter ModularForm TraceCongruence PowerSeries NumberField
open scoped Topology Manifold MatrixGroups NumberField

def Realized (k : ℤ) (h : ℕ) (coeff : ℕ → ℂ) : Prop :=
  ∃ (f : ℍ → ℂ) (G : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
    G.FiniteIndex ∧ (∀ g, 0 < w g) ∧ f ∈ weakForms G k w ∧ Expansion h coeff f

theorem weak_mul {k l : ℤ} {f g : ℍ → ℂ} {G H : Subgroup SL(2,ℤ)}
    {v w : SL(2,ℤ) → ℕ} (hv : ∀ a, 0 < v a) (hw : ∀ a, 0 < w a)
    (hf : f ∈ weakForms G k v) (hg : g ∈ weakForms H l w) :
    f * g ∈ weakForms (G ⊓ H) (k+l) (fun a ↦ v a * w a) := by
  refine ⟨hf.1.mul hg.1,?_,?_⟩
  · intro a ha
    rw [mul_slash_SL2,hf.2.1 a ha.1,hg.2.1 a ha.2]
  · intro a
    have pos := Nat.mul_pos (hv a) (hw a)
    obtain ⟨A,hA,aA⟩ := (hf.2.2 a).of_dvd pos (dvd_mul_right (v a) (w a))
    obtain ⟨B,hB,aB⟩ := (hg.2.2 a).of_dvd pos (dvd_mul_left (w a) (v a))
    exact ⟨A*B,hA.mul hB,fun z ↦ by rw [mul_slash_SL2]; exact congrArg₂ (·*·) (aA z) (aB z)⟩

/-- Multiplication by the normalized integral eta factor changes the
weight by l and preserves the exact prescribed expansion width. -/
theorem raise {A : Type*} [CommRing A] (ι : A →+* ℂ) {h : ℕ} (hh : 0 < h)
    (B : PowerSeries A) {k : ℤ} (l : ℤ)
    (f : Realized k h (fun n ↦ ι (B.coeff n))) :
    Realized (k+l) h (fun n ↦ ι ((B * map (Int.castRingHom A) (atWidth l h hh)).coeff n)) := by
  obtain ⟨F,G,w,hG,hw,hF,eF⟩ := f
  obtain ⟨H,v,hH,hv,hV⟩ := weak l
  let := hG
  let := hH
  refine ⟨F * factor l,G ⊓ H,_,inferInstance,fun a ↦ Nat.mul_pos (hw a) (hv a),weak_mul hw hv hF hV,?_⟩
  have eV : Expansion h (fun n ↦ ι ((map (Int.castRingHom A) (atWidth l h hh)).coeff n)) (factor l) := by
    simpa only [coeff_map,Int.coe_castRingHom,map_intCast] using expansion l h hh
  simpa only [coeff_mul] using RationalTranslation.expansion_mul ι (fun n ↦ B.coeff n)
    (fun n ↦ (map (Int.castRingHom A) (atWidth l h hh)).coeff n) eF eV

/-- A weight-zero conjugation theorem applies to any signed weight,
over the same coefficient ring and at the very same cusp and width. -/
theorem from_weight_zero {A : Type*} [CommRing A] (ι σ : A →+* ℂ) {h : ℕ} (hh : 0 < h)
    (zero : ∀ b : ℕ → A, Realized 0 h (ι ∘ b) → Realized 0 h (σ ∘ b))
    (k : ℤ) (a : ℕ → A) (f : Realized k h (ι ∘ a)) :
    Realized k h (σ ∘ a) := by
  let B := PowerSeries.mk a
  let D := map (Int.castRingHom A) (atWidth (-k) h hh)
  let U := map (Int.castRingHom A) (atWidth k h hh)
  have e : D * U = 1 := by rw [← map_mul,width_cancel,map_one]
  have H₁ : Realized k h (fun n ↦ ι (B.coeff n)) := by simpa [B,Function.comp_def] using f
  have H₂ : Realized 0 h (ι ∘ (fun n ↦ (B*D).coeff n)) := by
    simpa only [add_neg_cancel,Function.comp_def,D] using raise ι hh B (-k) H₁
  have H₃ := zero _ H₂
  have H₄ := raise σ hh (B*D) k H₃
  change Realized (0+k) h (fun n ↦ σ (((B*D)*U).coeff n)) at H₄
  simpa [mul_assoc,e,B,Function.comp_def] using H₄

/-- In the trace descent for number-field CDT it suffices to realize
the conjugates of weight-zero expansions with integral coefficients. -/
theorem numberFieldCDT_of_weight_zero {K : Type*} [Field K] [NumberField K]
    (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ)
    (zero : ∀ h : ℕ, 0 < h → ∀ a : ℕ → 𝓞 K,
      Realized 0 h (fun n ↦ ι (a n)) → ∀ σ : K →ₐ[ℚ] ℂ, Realized 0 h (fun n ↦ σ (a n))) :
    CongruenceFourier.NumberFieldCDT ι := by
  apply numberFieldCDT_of_embeddings cdt ι
  intro G fi k w hw f hf h hh a ex σ
  let transform (i : K →ₐ[ℚ] ℂ) : 𝓞 K →+* ℂ := i.toRingHom.comp (algebraMap (𝓞 K) K)
  exact from_weight_zero (transform ι) (transform σ) hh (fun b rb ↦ zero h hh b rb σ) k a
    ⟨f,G,w,fi,hw,hf,ex⟩
end OggCES.J0.EtaWeight
