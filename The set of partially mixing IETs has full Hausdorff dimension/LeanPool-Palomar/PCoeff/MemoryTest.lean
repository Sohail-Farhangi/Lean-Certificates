module

public import PCoeff.Conditional

/-! # Conditional densities give the local memory test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


omit [IsProbabilityMeasure μ] in
theorem Readable.cyl (h : Readable W) {a b : ℤ} {U : Set X}
    (hc : Cylinder W.letters a b U) : MeasurableSet U := by
  obtain ⟨E,rfl⟩ := realize W hc le_rfl (right_size a b)
  exact h _ _ _

theorem memory_of_conditionals (hr : Readable W) {e : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ e n) (ht : Tendsto e atTop (𝓝 0))
    (hf : ∀ {a b U}, Cylinder W.letters a b U → ∀ l : ℤ, b < l →
      ∃ f, Conditional μ W U l f ∧
        ∀ n, ∀ w : Word ι n, ∀ x ∈ atom W l w, ∀ y ∈ atom W l w, |f x - f y| ≤ e n) :
    Volumes.Local μ W (fun n ↦ 2*e n) := by
  refine ⟨hr,fun n ↦ mul_nonneg (by norm_num) (hn n),?_,?_⟩
  · simpa using ht.const_mul 2
  intro a b c d U V hU hV n w hl
  obtain ⟨f,hf',he⟩ := hf hU (c-n) hl
  have hw := cyl_atom (W := W) (c-n) w
  have hv : Cylinder W.letters (c-(n:ℤ)+n-1+1) d V := by
    simpa only [sub_add_cancel] using hV
  exact hf'.test hw hv (by omega) hr.cyl (he n w)

end Rare
end PMix.Fixed
