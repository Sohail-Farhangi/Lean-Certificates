module
public import Revision.Proposition29
public import Revision.XTTest

/-! Section 30 in the revised manuscript. The entropy conjecture remains open. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Lifting

variable {Z : Process} {A : Set Z.Y}

theorem proposition30_2 (ha : Z.Pos A) (n : ℕ) :
    ∃ (Y : Process) (D : Set Y.Y), ZeroEntropy Y ∧ Y.Pos D ∧
      ∀ I : Finset ℤ, 1 ≤ I.card → I.card ≤ n →
        Y.μ (block Y D I) ≤ Z.μ (block Z A I) :=
  proposition29_2 ha n

end Katznelson.TailBound

namespace Katznelson.Paper.Configurations
/-- A statement, not a theorem or an axiom. -/
def conjecture30_1 : Prop := conjecture29_1

end Katznelson.Paper.Configurations
end
