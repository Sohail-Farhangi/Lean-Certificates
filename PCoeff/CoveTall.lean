module

public import PCoeff.CoveUnfold

/-! # The first lower post cannot attain the first column height -/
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


theorem corner_pos (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m) (hτ : 0 ≤ τ)
    (hz : Apart z τ) : 0 < height p z i + z i := by
  have ht := full_top L₀.valid hc h₀
  rw [L₀.top] at ht
  have hg := ht.drop.head
  have hl := L₀.size
  have hp := hz ((j::U)++[i]) (by simp) (by simp; omega)
  rw [spanLen_append,show spanLen [i] z = z i by simp [spanLen],
    abs_of_nonneg (by simpa using hg)] at hp
  rw [L₀.height_top]
  exact hτ.trans_lt hp

theorem taller (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m) (hτ : 0 ≤ τ)
    (hz : Apart z τ)
    (hh : High (-z) 0 (min (height p z i) (height p z j)) (i::B)) :
    height p z j < height p z i ∧ height p z j ≤ -z i := by
  have hg := L₀.corner_pos hc h₀ hτ hz
  have ht := hh.head
  rw [Pi.neg_apply,zero_add] at ht
  rcases min_le_iff.mp ht with h|h
  · linarith
  exact ⟨by linarith,h⟩

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
