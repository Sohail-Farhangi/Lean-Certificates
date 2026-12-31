module

public import PCoeff.Skew
public import PMix.GridRows

/-! # Taking differences of rounded prefix positions along an order -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem prefix_rule (g : ℝ → ℝ) (s : ℝ) (w : List (Fin k)) (hw : w.Nodup)
    (h : ∀ j ∈ w, y j = g (s + position w x j + x j) - g (s + position w x j))
    (hi : i ∈ w) : position w y i = g (s + position w x i) - g s := by
  induction w generalizing s with
  | nil => contradiction
  | cons j w ih =>
    by_cases he : i = j
    · simp [position,he]
    obtain ⟨h₀,hw⟩ := List.nodup_cons.mp hw
    have hh (a) (ha : a ∈ w) : y a = g (s + x j + position w x a + x a) -
        g (s + x j + position w x a) := by
      have hn : a ≠ j := fun e ↦ h₀ (e ▸ ha)
      simpa only [position,hn,↓reduceIte,← add_assoc] using h a (List.mem_cons_of_mem _ ha)
    have h₁ : y j = g (s+x j) - g s := by
      simpa [position] using h j List.mem_cons_self
    have h₂ := ih (s + x j) hw hh ((List.mem_cons.mp hi).resolve_left he)
    simp only [position,he,↓reduceIte,h₁,h₂,← add_assoc]
    ring

end Absolute

end PMix.Fixed
