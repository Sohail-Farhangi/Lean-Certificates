module

public import PCoeff.TraverseMass

/-! # Missing starts bound the displacement on short levels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem displacement_bound (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hs : s = p.jump x ⬝ᵥ f) (hd : 0 ≤ d) (ht : d ≤ ∑ i, x i)
    (hm : missed p x f < d) : |s| ≤ d := by
  by_contra! he
  have hi : Ico 0 d ⊆ (good p x f s)ᶜ ∩ base x := by
    intro t hg
    refine ⟨fun h ↦ ?_,hg.1,hg.2.trans_le ht⟩
    have hf := h.1.1
    have hl := h.2.1.1
    change 0 ≤ t - max s 0 at hf
    change 0 ≤ t - max (-s) 0 at hl
    exact he.not_ge (abs_le.mpr
      ⟨by linarith only [hg.2,hl,le_max_left (-s) 0],
        by linarith only [hg.2,hf,le_max_left s 0]⟩)
  rw [missed_eq hp hx hs] at hm
  apply hm.not_ge
  have hh : volume.real (Ico 0 d) = d := by simp [measureReal_def,Real.volume_Ico,hd]
  exact hh.ge.trans (measureReal_mono hi (measure_ne_top_of_subset inter_subset_right
    (finite_base _)))

end Traverse
end PMix.Fixed
