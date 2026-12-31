module

public import PCoeff.SeaGap

/-! # Downward distances in bottom-row coordinates -/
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

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Under


theorem coincidence (h : Path (After p.bottom) i U j)
    (ha : 0 < a) (hi : a ≤ height p z i) (hj : a ≤ height p z j) :
    reaches p z i j U (-a - R p z i) := by
  have he : R p z j = R p z i + spanLen U z := h.distance z
  rw [height_roof,roof] at hi hj
  rw [reaches,Here,Here,roof,roof]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem base_estimate {F : Set ℝ} (he : F ⊆ {r | reaches p z i j U r})
    (hu : ∀ a ∈ Ioo b c, -a-R p z i ∈ F) : c-b ≤ volume.real F := by
  have hh : F ⊆ Ico (0-L p z i) (roof p z i-L p z i) := by
    intro r hr
    have hg := (he hr).1
    exact ⟨by linarith only [hg.1],by linarith only [hg.2]⟩
  have hl : Ioo (-c-R p z i) (-b-R p z i) ⊆ F := by
    intro r hr
    rw [show r = -(-r-R p z i)-R p z i by ring]
    exact hu _ ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
  have ht := measureReal_mono (μ:=volume) hl (measure_ne_top_of_subset hh measure_Ico_lt_top.ne)
  rw [Real.volume_real_Ioo,sub_sub_sub_cancel_right,neg_sub_neg] at ht
  exact (le_max_left _ _).trans ht

end Under

end Sea
end Riding
end Defect
end PMix.Fixed
