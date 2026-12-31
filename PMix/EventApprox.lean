module

public import PMix.ChainGap

/-! # Approximation in measure by names on one finite stage -/
@[expose] public section
noncomputable section
open Set PMix.Wedge PMix.Window PMix.Motion PMix.Cuts MeasureTheory Filter
open scoped Topology Classical
namespace PMix

def mismatch (E F : Set ℝ) := {x | flag E x ≠ flag F x}

theorem mismatch_eq (E F : Set ℝ) : mismatch E F = (E \ F) ∪ (F \ E) := by
  ext z
  by_cases h : z ∈ E <;> by_cases h' : z ∈ F <;> simp [flag,mismatch,h,h']

theorem mismatch_comm (E F : Set ℝ) : mismatch F E = mismatch E F := by
  rw [mismatch_eq,mismatch_eq,union_comm]

theorem mismatch_meas {E F : Set ℝ} (he : MeasurableSet E) (hf : MeasurableSet F) :
    MeasurableSet (mismatch E F) := by
  rw [mismatch_eq]
  exact (he.diff hf).union (hf.diff he)

theorem fail_compare {E F : Set ℝ} {T : ℝ → ℝ} (hT : MeasurePreserving T μ μ)
    (he : MeasurableSet E) (hf : MeasurableSet F) (n : ℕ) :
    μ.real (failAt T (flag E) n) ≤
      μ.real (failAt T (flag F) n) + 2 * μ.real (mismatch E F) := by
  have hi : failAt T (flag E) n ⊆ failAt T (flag F) n ∪
      (mismatch E F ∪ T^[n] ⁻¹' mismatch E F) := by
    intro x hx
    by_contra hn
    simp only [failAt,mismatch,mem_union,Set.mem_ofPred_eq,mem_preimage,not_or,not_not] at hn
    exact hx (hn.2.2.trans (hn.1.trans hn.2.1.symm))
  have hm := (measureReal_mono (μ:=μ) hi).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rwa [(hT.iterate n).measureReal_preimage (mismatch_meas he hf).nullMeasurableSet,← two_mul] at hm

end PMix
