module

public import PCoeff.RidingAgree
public import PCoeff.DefectCell

/-! # Horizontal passages with a prescribed count vector -/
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


def admits (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k)
    (U : List (Fin k)) (r : ℝ) := ∃ V, Sail p z i r V j ∧ vector V = vector U

def reaches (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k)
    (U : List (Fin k)) (r : ℝ) := Here p z i r ∧ Here p z j (r-spanLen U z)

omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem move (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hs : 0 ≤ s) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hr : reaches p z i j U r) (he : u+s = spanLen U x + v) :
    W.H.move s (cell P p x z i u r) = cell P p x z j v (r-spanLen U z) ↔
      admits p z i j U r := by
  rw [passage Z hd hz hs hu hv hr.1 hr.2]
  constructor
  · rintro ⟨V,hV,h₁,_⟩
    refine ⟨V,hV,read_grid hx (vector_grid _) (vector_grid _) ?_⟩
    rw [← span_vector,← span_vector]
    exact add_right_cancel (h₁.symm.trans he)
  rintro ⟨V,hV,h₁⟩
  refine ⟨V,hV,?_,?_⟩ <;> rw [span_vector V,h₁,← span_vector]
  exact he

end Sea
end Riding
end Defect
end PMix.Fixed
