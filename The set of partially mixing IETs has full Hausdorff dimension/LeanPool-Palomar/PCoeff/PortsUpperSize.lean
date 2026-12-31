module

public import PCoeff.PortsContour

/-! # An upper test and the signed size of the principal suffix letter -/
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

theorem Deal.high_next (hf : Solitary p) (hj : j ∈ C) :
    high p z i j C ≤ L p z j + z j := by
  obtain ⟨l,hl⟩ := (show Terminal p.top i from T.last.top).next T.last.valid.1
    (fun m ↦ (T.last.valid.2.2 m).1) (T.distinct hj)
  have he : L p z l = L p z j + z j := hl z
  refine high_le ?_ (fun _ hh ↦ (Cord.top_bounds hf T.last hj hh).1)
  rw [← he]
  exact T.room.1 l

theorem Deal.upper_size (hf : Solitary p) (hj : j ∈ C) :
    alpha p x i j * (L p z i - z j) ≤ ε := by
  have hm := T.high_next hf hj
  have ha := T.up j
  rw [burden,full_loss _ T.pos (T.last.top_tip T.pos (T.distinct hj))] at ha
  have hu := mul_le_mul_of_nonneg_left (alpha_le (p:=p) T.pos i j) (T.room.1 j)
  have hd : 0 ≤ dn p z j * share (Hinge.cell p i x)ᶜ (piece p.bottom x j) :=
    mul_nonneg (T.room.2 _) measureReal_nonneg
  unfold Suspend.up at ha hu
  unfold L at hm ⊢
  linarith only [ha,hu,hd,mul_le_mul_of_nonneg_left hm (show 0 ≤ alpha p x i j from measureReal_nonneg)]

end Ports

end Riding

end Defect

end PMix.Fixed
