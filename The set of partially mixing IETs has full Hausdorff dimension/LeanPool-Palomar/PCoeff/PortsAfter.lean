module

public import PCoeff.PortsBounds
public import PCoeff.PortsSolo

/-! # Straight passage keeps every interior top flag above the path -/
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


theorem head_one (h : Sail p z i r (n::U) j) : i = n := by cases h; rfl

theorem after_top (hp : p.Valid) (hf : Faithful p) (ht : Terminal p.top j)
    (hn : Next p z i n r) (hs : Sail p z n (r-z i) U j)
    (hu : vector (i::U) = left p j - left p i) :
    r - z i < 0 ∧ After p.top i n ∧ vector U = left p j - left p n := by
  have hne : i ≠ j := by
    rintro rfl
    rw [sub_self] at hu
    have hh := Arc.hit (i::U) (show i ∈ i::U from List.mem_cons_self)
    rw [hu] at hh
    exact (lt_irrefl _ hh).elim
  have hr := straight_top hp hf (.step hn hs) hne hu
  have ha : After p.top i n := by
    rcases hn with h | ⟨_,ha|⟨hi,_⟩⟩
    · exact (hr.not_ge h.1).elim
    · exact ha
    exact (hne (last_unique hi ht)).elim
  refine ⟨hr,ha,?_⟩
  have he : left p n = left p i + point i := step_row ha
  have hh : point i + vector U = left p j - left p i := by
    rw [cons_vector,Traverse.Region.vector_one] at hu
    exact hu
  rw [he]
  exact add_left_cancel (a:=point i) (hh.trans (by abel))

end Ports

end Riding

end Defect

end PMix.Fixed
