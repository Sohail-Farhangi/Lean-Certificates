module

public import RankOne.Extension
public import RankOne.UnitCircle

/-!
# Why the two formulations are equivalent

For any unitary U, intertwining with the circle multiplier is equivalent
to having an orthonormal basis consisting of a single bilateral orbit.
The forward direction uses the Fourier basis. In the converse direction,
send an orbit basis to that Fourier basis and extend the intertwining
identity by continuity. No dynamical assumptions are needed.
-/

@[expose] public section

noncomputable section

namespace RankOne

open MeasureTheory Filter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma step_fourier (k : ℤ) :
    mode 1 (@fourierBasis 1 _ k) = @fourierBasis 1 _ (k + 1) := by
  rw [← mode_fourier k, ← mode_add, add_comm,
    mode_fourier]

private lemma step_power (U : E ≃ₗᵢ[ℂ] E) (f : E) (k : ℤ) :
    (U ^ (k + 1)) f = U ((U ^ k) f) := by
  rw [add_comm, zpow_add, zpow_one]
  rfl

/-- The two conclusions of Theorem 1.1 for an arbitrary unitary.
The intertwiner is onto the whole circle space. -/
theorem model_iff_orbit (U : E ≃ₗᵢ[ℂ] E) :
    (∃ W : E ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle),
      ∀ f : E, W (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
        (fun z : Circle ↦ (z : ℂ) * W f z)) ↔
    ∃ (f : E) (b : HilbertBasis ℤ ℂ E), ∀ k : ℤ, (U ^ k) f = b k := by
  constructor
  · rintro ⟨W, hW⟩
    let J := W.trans circleEquiv.symm
    have hj (f : E) : J (U f) = mode 1 (J f) := by
      apply circleEquiv.injective
      have h (g : E) : circleEquiv (J g) = W g := circleEquiv.apply_symm_apply _
      rw [h]
      apply Lp.ext
      have hm := circle_multiplier (J f)
      rw [h] at hm
      exact (hW f).trans hm.symm
    let b : HilbertBasis ℤ ℂ E := .ofRepr (J.trans (@fourierBasis 1 _).repr)
    have hb (k : ℤ) : J (b k) = @fourierBasis 1 _ k :=
      J.apply_symm_apply _
    have next_b (k : ℤ) : U (b k) = b (k + 1) := by
      apply J.injective
      rw [hj, hb, hb, step_fourier]
    refine ⟨b 0, b, fun k ↦ ?_⟩
    refine Int.induction_on k ?_ (fun n ih ↦ ?_) (fun n ih ↦ ?_)
    · rw [zpow_zero]
      rfl
    · rw [step_power, ih, next_b]
    · apply U.injective
      rw [← step_power, next_b, sub_add_cancel, ih]
  · rintro ⟨f, b, hb⟩
    let J := b.repr.trans (@fourierBasis 1 _).repr.symm
    have hj (k : ℤ) : J (b k) = @fourierBasis 1 _ k := by
      change (@fourierBasis 1 _).repr.symm (b.repr (b k)) = _
      rw [b.repr_self, HilbertBasis.repr_symm_single]
    have next_b (k : ℤ) : U (b k) = b (k + 1) := by
      rw [← hb, ← hb, step_power]
    let A := J.toLinearIsometry.toContinuousLinearMap
    have h : A.comp U.toLinearIsometry.toContinuousLinearMap =
        (mode 1).toContinuousLinearMap.comp A := by
      apply agree_on_family b b.dense_span
      intro k
      change J (U (b k)) = mode 1 (J (b k))
      rw [next_b, hj, hj, step_fourier]
    refine ⟨J.trans circleEquiv, fun g ↦ ?_⟩
    have h' : J (U g) = mode 1 (J g) := DFunLike.congr_fun h g
    change circleEquiv (J (U g)) =ᵐ[circleMeasure] (fun z ↦ (z : ℂ) * circleEquiv (J g) z)
    rw [h']
    exact circle_multiplier _

end RankOne
