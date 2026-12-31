module

public import PCoeff.FilNear
public import PCoeff.CordFloor
public import PCoeff.PortsDeal
public import PCoeff.PortsWidths

/-! # Bottom labels preceding the dominant letter carry little overlap -/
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

theorem Deal.early (hf : Solitary p) (hj : j ∈ B) :
    alpha p x i j * L p z i ≤ ε := by
  obtain ⟨n,hn⟩ := T.last.out hj
  have ht : ¬ Terminal p.bottom j :=
    fun ht ↦ no_next T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) ht hn
  have hv : high p z i j C ≤ height p z j :=
    high_le (height_nn T.room j) fun _ hh ↦ Cord.nonterminal hf T.last ht hh
  have ha := T.up j
  rw [T.last.before T.pos hj (spanLen_nonneg _ T.pos)] at ha
  have hm := mul_le_mul hv (alpha_le (p:=p) T.pos i j) measureReal_nonneg (height_nn T.room j)
  linarith only [ha,hm]

theorem Deal.focus (hf : Solitary p) (hj : j ≠ i) (ha : ε < alpha p x i j * L p z i) :
    j ∈ C := by
  have hm := (T.last.valid.2.2 j).2
  rw [T.last.bottom,List.mem_append,List.mem_cons] at hm
  exact (hm.resolve_left fun h ↦ ha.not_ge (T.early hf h)).resolve_left hj

end Ports

end Riding

end Defect

end PMix.Fixed
