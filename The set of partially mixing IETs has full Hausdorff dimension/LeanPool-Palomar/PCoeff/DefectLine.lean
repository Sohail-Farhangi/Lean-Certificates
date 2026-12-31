module

public import PCoeff.DefectColumn

/-! # Assembling horizontal motion from westward seams -/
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


def TraceLine (W : Axes μ) (x : Fin k → ℝ) (P : ℝ → ℝ → X) (y : ℝ) :=
  ∀ u ∈ base x, ∀ v ∈ base x, W.H.move (v-u) (P u y) = P v y

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem line (hd : 0 < d)
    (h : ∀ u ∈ base x, ∃ c : ℝ, c ≤ u ∧
      W.H.move (u-c) (P c y) = P u y ∧
      (c = 0 ∨ d ≤ c ∧ W.H.move (-d) (P c y) = P (c-d) y)) :
    TraceLine W x P y := by
  have hi (n : ℕ) : ∀ u ∈ base x, u < n*d → W.H.move u (P 0 y) = P u y := by
    induction n with
    | zero =>
      intro u hu hn
      rw [Nat.cast_zero,zero_mul] at hn
      exact (hu.1.not_gt hn).elim
    | succ n ih =>
      intro u hu hn
      obtain ⟨c,hc,he,hc'⟩ := h u hu
      rcases hc' with rfl|⟨hg,hg'⟩
      · rwa [sub_zero] at he
      rw [Nat.cast_succ] at hn
      have hj := ih (c-d) ⟨sub_nonneg.mpr hg,by linarith only [hu.2,hc,hd]⟩
        (by linarith only [hn,hc])
      rw [← hg',sub_eq_add_neg,W.H.add] at hj
      have ht := (W.H.move (-d)).injective hj
      rw [← ht,← W.H.add,show c+(u-c) = u by ring] at he
      exact he
  have hi' (u : ℝ) (hu : u ∈ base x) : W.H.move u (P 0 y) = P u y := by
    obtain ⟨n,hn⟩ := exists_nat_gt (u/d)
    exact hi n u hu ((div_lt_iff₀ hd).mp hn)
  intro u hu v hv
  rw [← hi' u hu,← W.H.add,show u+(v-u) = v by ring]
  exact hi' v hv

end Defect

end PMix.Fixed
