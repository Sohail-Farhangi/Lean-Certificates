module

public import PCoeff.CoveUnfold
public import PCoeff.CoveReturn

/-! # The wrapped comparison supplies the missing reverse inequality -/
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


theorem reverse (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ i i (V++U)) (hτ : 0 ≤ τ) (hz : Apart z τ)
    (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m)
    (hh : High z 0 (height p z j) (j::U)) :
    -z i ≤ height p z j := by
  have hl := L₀.size
  have hlen : (j::U).length + (i::(V++U)).length ≤ 2*k := by simp; omega
  have hg := hz.path hlen (L₀.unfolded hc h₀ hh)
  rw [← L₀.height_top,L₀.circuit_height,← sub_eq_add_neg] at hg
  have hm := wrap L₀.valid hs hf hw L₀.circuit L₀.avoids (by omega)
    (fun _ ha hb ↦ L₀.returns hc ha hb) hτ hz (by rwa [← L₀.start_height])
  have hw' := hm.head
  rw [← L₀.start_height] at hw'
  linarith

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
