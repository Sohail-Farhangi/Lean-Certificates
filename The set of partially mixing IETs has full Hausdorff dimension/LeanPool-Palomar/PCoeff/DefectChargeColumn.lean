module

public import PCoeff.DefectColumn
public import PCoeff.DefectExclude

/-! # Charging the exceptional columns by their total widths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (h : Calibrated Z hm T)


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem Floor.charge_column (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (h₀ : ∑ l, x l = 1)
    (hb : FlatBase W x P d) (ha : a ∈ base x) (ha' : a+s ∈ base x)
    (hb₀ : b ∈ Ico 0 d) (hb₁ : b+v ∈ Ico 0 d)
    (h : W.V.move t (P a b) = P (a+s) (b+v)) (i : Fin k) :
    volume.real ((cell Z hm i).pull (miss W s (t-v))) ≤
      (2*|s| + stripLaw.real (faults W t (P a b))) * height p z i := by
  let G := faults W t (P a b)
  let D := excluded G a (L p x i) (x i) s
  have hi : (cell Z hm i).pull (miss W s (t-v)) ⊆ D ×ˢ Ico 0 (height p z i) := by
    rintro ⟨r,f⟩ ⟨⟨hr,hf⟩,hg⟩
    change r ∈ Ico 0 (x i) at hr
    refine ⟨?_,hf⟩
    change r ∈ D
    by_contra hn
    have hh : L p x i+r ∈ base x :=
      piece_subset_base Z.valid.1 (fun l ↦ (Z.valid.2.2 l).1) Z.widths i
        ⟨le_add_of_nonneg_right hr.1,add_lt_add_right hr.2 _⟩
    have hu := outside hn hr (by simpa [base,h₀] using ha) (by simpa [base,h₀] using hh)
    exact Z.propagate hb ha ha' hb₀ hb₁ h hr hu.1 hf hu.2 hg
  have he : volume (D ×ˢ Ico 0 (height p z i)) ≠ ∞ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (excluded_finite G a (L p x i) (x i) s) (by simp [Real.volume_Ico])
  refine (measureReal_mono hi he).trans ?_
  rw [Measure.volume_eq_prod,measureReal_prod_prod,
    show volume.real (Ico 0 (height p z i)) = height p z i by
      simp [measureReal_def,Real.volume_Ico,(Z.high i).le]]
  exact mul_le_mul_of_nonneg_right (excluded_bound ..) (Z.high i).le

end Defect

end PMix.Fixed
