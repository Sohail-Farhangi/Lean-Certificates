module

public import PCoeff.GullyDip

/-! # A change across an exterior letter cannot have both ends low -/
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

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


namespace Dip
variable (H₀ : Dip W S z A b c τ)
include H₀

theorem to_low (he : W = U++D₁++V) (hh : ∃ n ∈ D₁, n ∉ S)
    (hl : A + spanLen (U++D₁) z ≤ c) :
    b ≤ A + spanLen U z := by
  have hd := H₀.apart _ _ _ he hh
  have ha := H₀.pos.trans (H₀.high U (D₁++V) (by rw [he,List.append_assoc]))
  have hr := H₀.pos.trans (H₀.high (U++D₁) V he)
  rw [spanLen_append] at hr hl
  by_contra! hb
  exact hd.not_ge (abs_le.mpr ⟨by linarith,by linarith [H₀.small]⟩)

theorem from_low (he : W = U++D₁++V) (hh : ∃ n ∈ D₁, n ∉ S)
    (hl : A + spanLen U z ≤ c) :
    b ≤ A + spanLen (U++D₁) z := by
  have hd := H₀.apart _ _ _ he hh
  have ha := H₀.pos.trans (H₀.high U (D₁++V) (by rw [he,List.append_assoc]))
  have hr := H₀.pos.trans (H₀.high (U++D₁) V he)
  rw [spanLen_append] at hr ⊢
  by_contra! hb
  exact hd.not_ge (abs_le.mpr ⟨by linarith [H₀.small],by linarith⟩)

end Dip

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
