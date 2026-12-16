module
public import Katznelson.SquareTop
public import Katznelson.PointBridge
public import Katznelson.TestLevels

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open Katznelson.Paper
theorem incomparable :
    (∃ D : Set ℕ, TopRec D ∧ ¬ NilReturns D) ∧
    (∃ R : Set ℕ, NilReturns R ∧ ¬ TRn 1 R) := by
  obtain ⟨R,Y,hw,hn,_⟩ := theoremA
  refine ⟨⟨band 2 (Real.sqrt 2),square_top irrational_sqrt_two,
    fun h => Skew.impossible 1 _ (nil_point h 2)⟩,R,hn,?_⟩
  exact strict_test_failure hw.2.2.2.1 hw.2.2.2.2.2

end Katznelson.Steps
end
