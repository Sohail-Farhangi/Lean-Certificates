module

public import PCoeff.PortsLimit

/-! # Controlling every signed coordinate, including the bottom terminal one -/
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

theorem Deal.outside (hj : j ≠ i) (h : j ∉ C) :
    j ∈ B := by
  have hm := (T.last.valid.2.2 j).2
  rw [T.last.bottom,List.mem_append,List.mem_cons] at hm
  exact hm.resolve_right (fun he ↦ h (he.resolve_left hj))

theorem Deal.before_area (hj : j ∈ B) : height p z j * x j ≤ ε := by
  have hv := T.due j
  rwa [T.last.before T.pos hj (spanLen_nonneg _ T.pos)] at hv

theorem Deal.signed_before (hj : j ∈ B) :
    z j ≤ -R p z j := by
  obtain ⟨l,hl⟩ := T.last.out hj
  have ht : R p z l = R p z j + z j := hl z
  linarith only [ht,show 0 ≤ -R p z l from T.room.2 l]

theorem Deal.signed_above (hj : j ≠ i) :
    -L p z j ≤ z j := by
  obtain ⟨l,hl⟩ := (show Terminal p.top i from T.last.top).next T.last.valid.1
    (fun m ↦ (T.last.valid.2.2 m).1) hj
  have ht : L p z l = L p z j + z j := hl z
  linarith only [ht,show 0 ≤ L p z l from T.room.1 l]

theorem Deal.signed_suffix (hj : j ∈ C) :
    z j ≤ -R p z j + height p z i := by
  have hs := T.level (List.ne_nil_of_mem hj)
  obtain ⟨o,ho⟩ := terminal_of (T.last.valid.2.2 j).2
  by_cases he : j = o
  · subst o
    have ht : R p z j + z j = ∑ l, z l :=
      ho.total T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) z
    linarith only [ht,hs]
  obtain ⟨l,hl⟩ := ho.next T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) he
  have ht : R p z l = R p z j + z j := hl z
  linarith only [ht,show 0 ≤ -R p z l from T.room.2 l,height_nn T.room i]

end Ports

end Riding

end Defect

end PMix.Fixed
