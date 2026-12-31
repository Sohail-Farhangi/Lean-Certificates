module

public import PCoeff.PortsLinear

/-! # A single step records a switch or a wrap -/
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


def mark (t : ℝ) (i : Fin k) : Fin k → ℝ := if t < 0 then 0 else point i

theorem leg (hp : p.Valid) (ho : Terminal p.bottom o) (hn : Next p z i j r) :
    ∃ c : ℝ, 0 ≤ c ∧
      left p i + point i - left p j =
        height p (mark (r-z i) j - mark (r-z i) i + c • point o) := by
  rcases hn with ⟨h,ha⟩ | ⟨h,ha | ⟨hi,a,ha,hb⟩⟩
  · refine ⟨0,le_rfl,?_⟩
    rw [mark,mark,ite_eq_right h.not_gt,ite_eq_right h.not_gt,zero_smul,add_zero,
      minus,← switch hp,← switch hp]
    have he : right p j = right p i + point i := step_row ha
    rw [he]
    abel
  · refine ⟨0,le_rfl,?_⟩
    have he : left p j = left p i + point i := step_row ha
    simp only [mark,ite_eq_left h,zero_smul,add_zero,nil,he,sub_self]
  refine ⟨1,zero_le_one,?_⟩
  obtain rfl := last_unique ho ha
  have he : left p j = left p o + point o := step_row hb
  rw [mark,mark,ite_eq_left h,ite_eq_left h,sub_zero,one_smul,zero_add,
    ← switch hp,last_row hp hi ho,he]
  abel

end Ports

end Riding

end Defect

end PMix.Fixed
