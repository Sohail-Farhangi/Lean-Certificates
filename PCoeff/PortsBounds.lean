module

public import PCoeff.PortsShallow
public import PCoeff.PortsOpen

/-! # Bottom threshold and first top successor -/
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


theorem straight_bottom (hp : p.Valid) (hf : Faithful p)
    (h : Sail p z i r U j) (hne : i ≠ j)
    (hu : vector U = Barrier.crossVector p i j) : 0 ≤ r-z i := by
  have hl : vector U i ≤ 1 := by rw [hu]; exact Barrier.bound_cross hp i j i
  have he : left p i + vector U - left p j = height p (point j - point i) := by
    rw [hu,minus,← switch hp,← switch hp]
    change left p i + (right p j - right p i) - left p j = _
    abel
  have hh := step_read hp hf h hne hl he (by simp [Finset.sum_sub_distrib])
  by_contra! hn
  simp [point,mark,hn,hne] at hh

theorem lower_bound (hf : Faithful p) (hI : End p i B C) (hj : j ≠ i)
    (hh : Barrier.Bot p z i j C y) :
    R p z i + z i ≤ y ∧ -height p z i ≤ y := by
  have hv := shallow hf hI hh
  rw [Barrier.Bot,ite_eq_left hv] at hh
  obtain ⟨U,hU,he⟩ := hh
  have hb := straight_bottom hI.valid hf hU hj.symm he
  constructor <;> linarith only [hv,hb]

theorem upper_bound (hp : p.Valid) (hf : Faithful p) (hj : j ≠ i)
    (hh : Barrier.route p z i j [] y) : y < L p z j + z j := by
  obtain ⟨_,U,hU,he⟩ := hh
  have ha : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
  rw [profile,ha,nil,zero_sub,neg_sub] at he
  have hb := straight_top hp hf hU hj he
  rw [Edge.cost,ha,dotProduct_zero] at hb
  linarith only [hb]

end Ports

end Riding

end Defect

end PMix.Fixed
