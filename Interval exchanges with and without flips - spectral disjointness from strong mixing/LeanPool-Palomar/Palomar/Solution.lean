module
public import Palomar.Challenge
public import IET

/-! # Proofs of the review targets -/

@[expose] public section

namespace IET
universe u

theorem solve : TheoremA.{u} := theoremA

theorem solve_partition : PartitionTheorem.{u} := by
  intro ι inst a b P
  have h := theoremA.{u} P.model P.signed
  exact ⟨h,h.vectors⟩

end IET
