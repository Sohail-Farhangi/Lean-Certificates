module
public import IET.PaperVectors

/-! # Theorem A — review interface

No solution or obstruction is imported here. The first target is stated on
an interval with normalized length and an invertible measure-preserving
piecewise isometry. The second derives the same conclusions, and explicit
disjointness on vectors, directly from a geometric partition.
-/

@[expose] public section
namespace IET
universe u

abbrev TheoremA : Prop := StatementA.{u}

def PartitionTheorem : Prop :=
  ∀ {ι : Type} [Fintype ι] {a b : ℝ} (P : Partition ι a b),
    Conclusions.{u} P.model ∧ VectorDisjoint.{u} P.model

end IET
