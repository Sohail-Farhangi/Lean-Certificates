module

public import PCoeff.PortsSmall

/-! # Two possible height regimes for a terminal principal letter -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

theorem Deal.small_height (hf : Solitary p) (hj : j ∈ C)
    (hs : height p z i ≤ ∑ l, z l) : height p z j * x j ≤ ε := by
  simpa only [max_eq_left (sub_nonpos.mpr hs),sub_zero] using T.shear hf hj

theorem Deal.signed_close (hf : Solitary p) (hj : j ∈ C)
    (ht : Terminal p.bottom j) (hs : ∑ l, z l ≤ height p z i) :
    alpha p x i j * |z j - L p z i| ≤ 2*ε := by
  have hh := T.shear_overlap hf hj
  have he := T.dominant_gap hj
  have hr : R p z j + z j = ∑ l, z l :=
    ht.total T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) z
  rw [max_eq_right (sub_nonneg.mpr hs),height_roof,height_roof,roof,roof,← hr] at hh
  have hv := T.upper_size hf hj
  have hu := mul_nonneg (show 0 ≤ alpha p x i j from measureReal_nonneg)
    (show 0 ≤ L p z j from T.room.1 j)
  rcases le_total (L p z i) (z j) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [he,hh,hu]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [hv,T.positive]

end Ports

end Riding

end Defect

end PMix.Fixed
