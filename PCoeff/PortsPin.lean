module

public import PCoeff.PortsProduct

/-! # Bounds at the pin and the free coordinates -/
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

theorem Deal.pin (hs : C ≠ []) (ht : 0 ≤ ∑ m, z m) : |z i| ≤ height p z i := by
  have he : L p z i + z i = ∑ l, z l :=
    (show Terminal p.top i from T.last.top).total T.last.valid.1
      (fun l ↦ (T.last.valid.2.2 l).1) z
  have hl := T.level hs
  rw [abs_le]
  constructor
  · rw [height_roof,roof]
    linarith only [ht,he,show 0 ≤ -R p z i from T.room.2 i]
  linarith only [he,hl,show 0 ≤ L p z i from T.room.1 i]

theorem Deal.free (hj : j ≠ i) : position p.top (Pi.single j 1) i = 1 := by
  obtain ⟨A,hA⟩ := T.last.top
  have hn := T.last.valid.1
  have hm := (T.last.valid.2.2 j).1
  rw [hA] at hn hm ⊢
  have ht : j ∈ A := (List.mem_append.mp hm).resolve_right (by simp [hj])
  rw [suffix_position hn,spanLen,← List.sum_toFinset _ (List.nodup_append.mp hn).1]
  simp [Pi.single_apply,ht]

end Ports

end Riding

end Defect

end PMix.Fixed
