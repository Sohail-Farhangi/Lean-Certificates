module

public import PMix.Diffuse

/-! # Stability under passage to the continuous part of a spectral measure -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {ν ν' : Measure ℝ} [IsFiniteMeasure ν]
    {p : ℕ} {η β c C : ℝ}

theorem GridEstimate.mono (g : GridEstimate ν H p η β c C) (h : ν' ≤ ν) :
    GridEstimate ν' H p η β c C := by
  intro s hs
  obtain ⟨n,I,R,he,hm,hd,hu,hb⟩ := g s hs
  refine ⟨n,I,R,he.filter_mono (ae_mono h),hm,hd,hu,?_⟩
  intro i j hj d E hi hm' hd' hw
  exact (ENNReal.toReal_mono (measure_ne_top ν E) (h E)).trans (hb i j hj d E hi hm' hd' hw)

end PMix.Cascade
