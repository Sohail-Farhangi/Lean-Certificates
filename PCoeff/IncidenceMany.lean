module

public import PCoeff.IncidenceFew

/-! # A zero of the score outside countably many open events -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {U : ℕ → Set (Space k × Space k)} {N : ℕ}


theorem countable_good (hX : Cloud μ X D ε R) (hY : Cloud ν Y D ε R)
    (h : Charged μ ν X B M L n)
    (ho : ∀ j, IsOpen (U j))
    (hU : ∀ j, ∀ᶠ m : ℕ in atTop, (fog μ ν B m).real (U j) ≤ C*(1/2)^j)
    (hC : 0 ≤ C) (hl : C*2 < L) :
    ∃ x ∈ X, ∃ y ∈ Y, B x y = 0 ∧ ∀ j, (x,y) ∉ U j := by
  choose z hz he hu using fun i ↦ finite_good hX hY h hU hC hl (Finset.range i) i
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,φ,hφ,ht⟩ := (hX.compact.prod hY.compact).tendsto_subseq hz
  refine ⟨x,hx,y,hy,?_,?_⟩
  · exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
      (((kernel_cont B).tendsto (x,y)).comp ht).abs
      (width_zero.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun i ↦ (he (φ i)).le))
  intro j hj
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually ((ho j).eventually_mem hj)).and
    (hφ.tendsto_atTop.eventually (eventually_gt_atTop j))).exists
  exact hu _ _ (Finset.mem_range.mpr hi') hi

end Incidence

end PMix.Fixed
