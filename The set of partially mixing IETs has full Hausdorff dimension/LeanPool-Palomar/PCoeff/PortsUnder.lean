module

public import PCoeff.PortsBelow

/-! # Bottom agreement travels along the bottom prefix -/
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

theorem after_bottom (hp : p.Valid) (hf : Faithful p)
    (hn : Next p z i n r) (hs : Sail p z n (r-z i) U j)
    (hu : vector (i::U) = right p j - right p i) :
    0 ≤ r - z i ∧ After p.bottom i n ∧ vector U = right p j - right p n := by
  have hne : i ≠ j := by
    rintro rfl
    rw [sub_self] at hu
    have hh := Arc.hit (i::U) (show i ∈ i::U from List.mem_cons_self)
    rw [hu] at hh
    exact (lt_irrefl _ hh).elim
  have hr := straight_bottom hp hf (.step hn hs) hne hu
  have ha : After p.bottom i n := (hn.resolve_right (fun h ↦ h.1.not_ge hr)).2
  refine ⟨hr,ha,?_⟩
  have he : right p n = right p i + point i := step_row ha
  have hh : point i + vector U = right p j - right p i := by
    rw [cons_vector,Traverse.Region.vector_one] at hu
    exact hu
  rw [he]
  exact add_left_cancel (a:=point i) (hh.trans (by abel))

end Ports

end Riding

end Defect

end PMix.Fixed
