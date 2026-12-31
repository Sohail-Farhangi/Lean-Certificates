module

public import PCoeff.PortsWrapped

/-! # Top height cuts for either type of successful route -/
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


theorem top_bounds (hf : Faithful p) (hI : End p i B C) (hne : j ≠ i)
    (hh : y ∈ Barrier.upperSet p z i j C) :
    y < L p z j + z j ∧ ∀ l, left p j l < left p i l → l ≠ j → y < L p z l := by
  obtain ⟨hy,hh|⟨_,hh⟩⟩ := hh
  · refine ⟨upper_bound hI.valid hf hne hh,?_⟩
    intro l hl hj
    obtain ⟨_,U,hU,he⟩ := hh
    have ha : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
    rw [profile,ha,nil,zero_sub,neg_sub] at he
    have hb := trace_top hI.valid hf hU hI.top he hl hj
    rw [Edge.cost,ha,dotProduct_zero] at hb
    linarith only [hb]
  exact wrap_bounds hI.valid hf hI.top hne hh hy.2

theorem nonterminal (hf : Faithful p) (hI : End p i B C) (hne : j ≠ i)
    (ht : ¬ Terminal p.bottom j) (hh : y ∈ Barrier.upperSet p z i j C) :
    y < height p z j := by
  rcases hh.2 with ⟨hh,_⟩ | ⟨_,hh⟩
  · have hv := hh.2
    rw [Edge.cost,show vector ([] : List (Fin k)) = 0 by ext; simp [vector,Rauzy.visits],
      dotProduct_zero] at hv
    rw [height_roof]
    linarith only [hv]
  exact (ht (last_only hI.valid hf hne hh)).elim

end Ports

end Riding

end Defect

end PMix.Fixed
