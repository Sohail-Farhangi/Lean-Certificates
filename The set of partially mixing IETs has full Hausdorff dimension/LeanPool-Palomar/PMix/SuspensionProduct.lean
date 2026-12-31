module

public import PMix.SuspensionMeas
public import PMix.Geometry

/-! # Measure-preserving maps on the unfolded suspension -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set MeasureTheory
variable {A : Type*} [MeasurableSpace A] {R : RoofMap A}
  {μ : Measure A} [SFinite μ]

theorem preserve_translate (μ : Measure A) [SFinite μ] (t : ℝ) :
    MeasurePreserving (translate t) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume t)

namespace Regular
variable (h : R.Regular) (hp : MeasurePreserving R.base μ μ)
include h hp

theorem preserve_step : MeasurePreserving R.deck (μ.prod volume) (μ.prod volume) := by
  apply hp.skew_product (g := fun x y ↦ y - R.roof x)
    (measurable_snd.sub (h.height.comp measurable_fst))
  exact ae_of_all _ fun x ↦ by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ)
      (-R.roof x)).map_eq

theorem preserve_back : MeasurePreserving R.deck.symm (μ.prod volume) (μ.prod volume) := by
  let e : (A × ℝ) ≃ᵐ A × ℝ := ⟨R.deck,h.step,h.back⟩
  exact (show MeasurePreserving e (μ.prod volume) (μ.prod volume) from
    h.preserve_step hp).symm

theorem preserve_pow (i : ℤ) :
    MeasurePreserving ⇑(R.deck ^ i) (μ.prod volume) (μ.prod volume) := by
  induction i using intSteps with
  | zero => rw [zpow_zero]; exact MeasurePreserving.id _
  | succ n ih =>
    rw [show ⇑(R.deck ^ (n+1)) = R.deck ∘ ⇑(R.deck ^ n) from
      funext fun x ↦ R.deck_succ x n]
    exact (h.preserve_step hp).comp ih
  | pred n ih =>
    rw [show ⇑(R.deck ^ (n-1)) = R.deck.symm ∘ ⇑(R.deck ^ n) from
      funext fun x ↦ R.deck_sub x n]
    exact (h.preserve_back hp).comp ih

end Regular
end PMix.RoofMap
