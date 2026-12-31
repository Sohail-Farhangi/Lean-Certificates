module

public import PCoeff.CoveBoth
public import PCoeff.CoveCone

/-! # Forcing the two ordinary paths to pass at the smaller height -/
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


theorem below_top (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ j i U) (hτ : 0 ≤ τ) (hz : Apart z τ) (hc : z ∈ cone p) :
    High z 0 (min (height p z i) (height p z j)) (j::U) := by
  have hlen := L₀.size
  have hl : (j::U).length + (i::B).length ≤ 2*k := by simp; omega
  have hh := hz.both hl (L₀.proper hc).1
  rw [← L₀.height_top,← L₀.height_bot,← (L₀.origins z).1] at hh
  have ht := upper L₀.valid hs hf hw L₀.upper_path (by omega)
    (min_le_right ..) (min_le_left ..) hτ hz hh
  rwa [(L₀.origins z).1] at ht

theorem below_bot (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ i j B) (hτ : 0 ≤ τ) (hz : Apart z τ) (hc : z ∈ cone p) :
    High (-z) 0 (min (height p z i) (height p z j)) (i::B) := by
  have hlen := L₀.size
  have hl : (i::B).length + (j::U).length ≤ 2*k := by simp; omega
  have hh := hz.neg.both hl (L₀.proper hc).2
  rw [span_negative,span_negative,neg_neg,← L₀.height_top,← L₀.height_bot,min_comm,
    ← show -R p z i = 0 by rw [(L₀.origins z).2,neg_zero]] at hh
  have ht := lower L₀.valid hs hf hw L₀.lower_path (by omega)
    (min_le_left ..) (min_le_right ..) hτ hz hh
  rwa [(L₀.origins z).2,neg_zero] at ht

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
