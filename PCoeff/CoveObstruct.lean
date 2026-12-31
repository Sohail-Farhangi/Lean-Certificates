module

public import PCoeff.CoveBarrier
public import PCoeff.CoveWide
public import PCoeff.CoveTall
public import PCoeff.CoveReverse

/-! # Separated short sums exclude the configuration with two broad exterior intervals -/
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

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀


theorem obstruct (hk : 3 ≤ k) (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ i j B) (hx : ∀ m, 0 ≤ x m)
    (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m) (hτ : 0 ≤ τ) :
    ¬ Apart z τ := by
  intro hz
  obtain ⟨hu,hv⟩ := L₀.wide hx hτ hw
  obtain ⟨hi,hh⟩ := L₀.taller hc h₀ hτ hz (L₀.below_bot hs hf hw hτ hz hc)
  have ht := L₀.below_top hs hf hu hτ hz hc
  rw [min_eq_right hi.le] at ht
  have he := hh.antisymm (L₀.reverse hs hf hv hτ hz hc h₀ ht)
  have hB : spanLen B z = 0 := by
    rw [L₀.height_bot,neg_inj] at he
    simpa [spanLen] using he
  have hl := L₀.size
  have hg := hz B (by rintro rfl; simp at hl; omega) (by omega)
  rw [hB,abs_zero] at hg
  exact hg.not_ge hτ

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
