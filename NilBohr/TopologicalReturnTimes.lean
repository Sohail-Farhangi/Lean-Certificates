module

public import NilBohr.NeighborhoodConsequences
public import Mathlib.Topology.Closure

/-!
# The topological deduction after Theorem 4.1

This file proves the short argument following the external return-neighborhood
theorem. The local special-polynomial neighborhood property is an explicit
hypothesis, not an axiom and not a proved fact about nilmanifolds here.
No continuity or nilpotence assumption is needed for the deduction itself.
-/

@[expose] public section

namespace NilBohr.TopologicalReturnTimes

variable {X : Type*} [TopologicalSpace X]

/-- Positive return times of a point under iteration of a map. -/
def returnTimes (T : X → X) (x : X) (U : Set X) : Set ℕ :=
  {n | 0 < n ∧ (T^[n]) x ∈ U}

/-- The local conclusion supplied by the Theorem 4.1 in the paper.
It remains an explicit hypothesis for the generic topological deduction. -/
def HasSpecialReturnNeighborhoods (T : X → X) (x : X) : Prop :=
  ∀ V : Set X, IsOpen V → x ∈ V →
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
      ∃ ρ : ℝ, 0 < ρ ∧ specialNeighborhood P ρ ⊆ returnTimes T x V

/-- If returns to neighborhoods of `x` contain special-polynomial
neighborhoods, nil-Bohr recurrent return times to `U` force `x` into its
closure. The external neighborhood characterization is a visible hypothesis. -/
theorem mem_closure_of_nilBohrRecurrent_returnTimes
    (T : X → X) (x : X) (hreturn : HasSpecialReturnNeighborhoods T x)
    (U : Set X) (hrec : NilBohrRecurrent (returnTimes T x U)) :
    x ∈ closure U := by
  by_contra hx
  obtain ⟨m, hm, P, ρ, hρ, hsub⟩ :=
    hreturn (closure U)ᶜ isClosed_closure.isOpen_compl hx
  obtain ⟨d, hd, hdU, happrox⟩ := hrec m hm P ρ hρ
  have hdV : d ∈ returnTimes T x (closure U)ᶜ := hsub ⟨hd, happrox⟩
  exact hdV.2 (subset_closure hdU.2)

/-- The deduction after Theorem 4.1: away from the closure of the target,
the positive return-time set cannot be 2-large. This does not claim to prove
the external nilmanifold return-neighborhood characterization. -/
theorem not_twoLarge_returnTimes_of_not_mem_closure
    (T : X → X) (x : X) (hreturn : HasSpecialReturnNeighborhoods T x)
    (U : Set X) (hx : x ∉ closure U) :
    ¬ TwoLarge (returnTimes T x U) := by
  intro hlarge
  exact hx (mem_closure_of_nilBohrRecurrent_returnTimes T x hreturn U
    (Theorems.twoLarge_nilBohrRecurrent hlarge))

end NilBohr.TopologicalReturnTimes
