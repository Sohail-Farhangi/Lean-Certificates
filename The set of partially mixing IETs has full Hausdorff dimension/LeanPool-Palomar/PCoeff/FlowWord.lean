module

public import PCoeff.DefectTest
public import PCoeff.EdgeDuration

/-! # From a word score back to actual agreement of flows -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem Floor.word (Z : Floor W p x z d P) (he : follows p x w a b) :
    P a (cost (height p z) w) = P b 0 := by
  induction w generalizing a with
  | nil =>
    change a = b at he
    simp [cost,vector,visits,dotProduct,he]
  | cons i w ih =>
    rw [follows] at he
    rw [show i::w = [i]++w from rfl,cost_add,cost_one,Z.first_return he.1]
    exact ih he.2

theorem Floor.of_good (Z : Floor W p x z d P)
    (hs : |s| ≤ d) (hp : ∀ a ∈ Icc 0 d, W.H.move (-a) q = P (r-a) y)
    (ht : r ∈ Edge.good p x f s) :
    q ∈ seek W s (height p z ⬝ᵥ f) := by
  obtain ⟨w,_,hw,hf⟩ := ht.2.2
  apply (Z.compare hs hp).mpr
  rw [← roof_eq Z.valid hf]
  exact Z.word hw

end Defect
end PMix.Fixed
