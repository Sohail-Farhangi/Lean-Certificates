module

public import PCoeff.SeaMove

/-! # The vertical comparison is constant on the whole overlap -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem flight (Z : Floor W p x z d P) (hr : W.V.move t (cell P p x z i u r) =
    cell P p x z j v (r-a)) (b : ℝ) :
    W.V.move t (cell P p x z i u b) = cell P p x z j v (b-a) := by
  unfold cell at hr ⊢
  rw [Z.up] at hr ⊢
  have he := congrArg (W.V.move (b-r)) hr
  rw [Z.up,Z.up,show L p z i+r+t+(b-r) = L p z i+b+t by ring,
    show L p z j+(r-a)+(b-r) = L p z j+(b-a) by ring] at he
  exact he

theorem fork (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hs : 0 ≤ s) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (he : u+s = spanLen U x + v) (t : ℝ) :
    (∀ r, reaches p z i j U r → admits p z i j U r → cell P p x z i u r ∈ miss W s t) ∨
    (∀ r, reaches p z i j U r → ¬ admits p z i j U r → cell P p x z i u r ∈ miss W s t) := by
  by_cases hc : ∃ r, W.V.move t (cell P p x z i u r) = cell P p x z j v (r-spanLen U z)
  · obtain ⟨a,ha⟩ := hc
    right
    intro r hr hf h
    exact hf ((move Z hd hz hx hs hu hv hr he).mp (h.trans (flight Z ha r)))
  left
  intro r hr h h'
  exact hc ⟨r,h'.symm.trans ((move Z hd hz hx hs hu hv hr he).mpr h)⟩

end Sea
end Riding
end Defect
end PMix.Fixed
