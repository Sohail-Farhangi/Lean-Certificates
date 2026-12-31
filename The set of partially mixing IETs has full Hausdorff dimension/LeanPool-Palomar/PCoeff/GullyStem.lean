module

public import PCoeff.GullyTip

/-! # The part of the row before the first low post -/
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


theorem stem_high (he : i::U = W++[j])
    (hh : ∀ U₁ n U₂, U = U₁++n::U₂ → b ≤ A+z i + spanLen U₁ z) :
    High z A b W := by
  rintro E F hn hE
  subst W
  cases E with
  | nil => contradiction
  | cons l E =>
    rw [List.cons_append,List.cons_append] at he
    obtain ⟨rfl,ht⟩ := List.cons.inj he
    rw [show spanLen (i::E) z = z i + spanLen E z by simp [spanLen],← add_assoc]
    cases F with
    | nil => exact hh E j [] (by simpa using ht)
    | cons m F => exact hh E m (F++[j]) (by simpa using ht)

theorem tip_span (he : i::U = W++[j]) :
    A + z i + spanLen U z = A + spanLen W z + z j := by
  have hh : spanLen (i::U) z = spanLen (W++[j]) z := by rw [he]
  simp [spanLen] at hh
  unfold spanLen
  linarith

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
