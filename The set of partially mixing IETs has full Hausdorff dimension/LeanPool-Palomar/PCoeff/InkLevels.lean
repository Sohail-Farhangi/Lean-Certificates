module

public import PCoeff.InkFlat

/-! # All levels stay within a single unit step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem flat_interval (hp : p.Valid) (hv : height p v = 0)
    (hz : ∀ i, 0 < height p z i)
    (hn : ∀ j, j ≠ w → 0 ≤ v j) (hw : -1 ≤ v w)
    (hf : Monotone F') (he : F' (position p.top v w) ≤ F' (position p.top v w - 1)) :
    F' (∑ i, v i) = F' 0 ∧ ∀ i, F' (position p.top v i) = F' 0 := by
  apply flat hp hv hz
  intro i
  apply sub_nonneg.mpr
  by_cases hi : i = w
  · subst i
    exact he.trans (hf (by linarith))
  exact hf (le_add_of_nonneg_right (hn i hi))

theorem levels (hp : p.Valid) (hv : height p v = 0)
    (hz : ∀ i, 0 < height p z i)
    (hn : ∀ j, j ≠ w → 0 ≤ v j) (hw : -1 ≤ v w) :
    position p.top v w ≤ 1 ∧ (∑ i, v i) ≤ position p.top v w ∧
    ∀ i, position p.top v i ∈ Icc (position p.top v w - 1) (position p.top v w) := by
  let m := position p.top v w
  obtain ⟨_,h⟩ := flat_interval hp hv hz hn hw (F':=fun t ↦ min (m-1) t)
    (fun a b hab ↦ min_le_min le_rfl hab) (by dsimp [m]; rw [min_self]; exact min_le_left _ _)
  obtain ⟨h',g⟩ := flat_interval hp hv hz hn hw (F':=fun t ↦ max m t)
    (fun a b hab ↦ max_le_max le_rfl hab) (by dsimp [m]; rw [max_self]; exact le_max_left _ _)
  have hh : m-1 = min (m-1) 0 := by
    simpa only [min_eq_left (show m - 1 ≤ position p.top v w by unfold m; linarith)] using h w
  have hg : m = max m 0 := (max_self m).symm.trans (g w)
  refine ⟨by change m ≤ 1; linarith only [hh.trans_le (min_le_right _ _)],
    (le_max_right _ _).trans_eq (h'.trans hg.symm),fun i ↦ ?_⟩
  exact ⟨(hh.trans (h i).symm).trans_le (min_le_right _ _),
    (le_max_right _ _).trans_eq ((g i).trans hg.symm)⟩

end Ink

end Hinge

end Prism
end PMix.Fixed
