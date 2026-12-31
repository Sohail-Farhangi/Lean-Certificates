module

public import PMix.Counting
public import PMix.EigenSeparation

/-! # The arithmetic estimate of Section 3 in terms of polynomial data -/
@[expose] public section
noncomputable section
open NumberField PMix.Rounding Polynomial
namespace PMix.Arithmetic

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Given the normalized number-field Subspace Theorem, an expanding
conjugate different from the reference conjugate, together with a
reciprocal escape place, suffices. No right eigenvector is assumed. -/
theorem lacunary (H : NormalizedSubspace K)
    {p : ℤ[X]} (hp : p.Monic) (hd : 0 < p.natDegree)
    {l : ℝ} (hl : 1 < l) (hlp : aeval l p = 0)
    {β : K} (hr : aeval β p = 0) (hu : IsIntegral ℤ β⁻¹)
    (hc : Fintype.card (InfinitePlace K) = p.natDegree)
    (hinj : Function.Injective (fun w ↦ realPlace w β))
    (hpos : ∀ w, 0 < realPlace w β)
    (w : InfinitePlace K) (hβ : 1 < realPlace w β) (hne : realPlace w β ≠ l)
    (σ : K →+* ℝ) (hσ : σ β = l⁻¹) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : ℝ, 0 < a → ScalarSuperLog l a b η := by
  obtain ⟨v,hv,hv₀,hi⟩ := powerCompanion_integral_right hd hp rfl hr
  have he := powerCompanion_eigen hp rfl hlp
  let P : PlaceData (powerCompanion p.natDegree p) v β l :=
    ⟨he,hv,hl,hi,⟨p,hp,hr⟩,hu,hv.evalRow_ne_zero_of_card hv₀ realPlace hc hinj,
      hpos,w,hβ,hne,σ,hσ⟩
  exact P.scalar H hd

end PMix.Arithmetic
