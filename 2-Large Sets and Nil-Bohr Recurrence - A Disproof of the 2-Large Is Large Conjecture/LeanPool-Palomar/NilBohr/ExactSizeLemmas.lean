module

public import NilBohr.ActualSizeColoring

/-!
# Exact compact-finiteness and interval-nonconstancy statements

These complete the literal conclusions of Lemmas 3.3 and 3.4, beyond the
weaker finite-selection and normalized-family versions needed by the main proof.
-/

@[expose] public section

noncomputable section

namespace NilBohr.SizeFunction

open Matrix PolynomialRounding

variable {n : ℕ}

/-- On a compact set of unitriangular matrices, the union of ALL minimizing
lattice corrections is finite. This is stronger than choosing one minimizer
from a finite set at each point. -/
theorem finite_all_minimizers_on_compact
    (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (hK : IsCompact K) (hunit : ∀ A ∈ K, UnitUpper A) :
    Set.Finite {C : Lattice n | ∃ A ∈ K, size A = energy (A * C.val)} := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_energy.continuousOn
  obtain ⟨T, hT⟩ := hK.bddAbove_image continuous_adjugateBudget.continuousOn
  apply (finite_lattice_box (T * (B + 1))).subset
  rintro C ⟨A, hA, heq⟩ i j
  apply correction_entry_bound A (hunit A hA) C B T ?_ ?_ i j
  · rw [← heq]
    exact (size_le A (latticeOne n)).trans
      (by simpa [latticeOne] using hB (Set.mem_image_of_mem energy hA))
  · exact hT (Set.mem_image_of_mem adjugateBudget hA)

end NilBohr.SizeFunction

namespace NilBohr.ActualSizeColoring

open Polynomial Matrix PolynomialRounding MatrixPolynomialOscillation SizeFunction

variable {n : ℕ}

/-- The actual lattice-minimum size is nonconstant on every nondegenerate
real interval along every nonconstant unitriangular polynomial curve.
The witnesses `u,v` need not belong to the interval under consideration. -/
theorem polynomial_size_varies_on_interval
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v)
    (a b : ℝ) (hab : a < b) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b,
      size (evalMat Q s) ≠ size (evalMat Q t) := by
  classical
  let K := (fun t : ℝ => evalMat Q t) '' Set.Icc a b
  have hcurve : Continuous (fun t : ℝ => evalMat Q t) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (Q i j).continuous
  have hK : IsCompact K := isCompact_Icc.image hcurve
  have hunit : ∀ A ∈ K, UnitUpper A := by
    rintro _ ⟨t, ht, rfl⟩
    exact unitUpper_evalMat Q hQ t
  obtain ⟨S, hS⟩ := finite_selection_on_compact K hK hunit
  let T := S.image (fun C : Lattice n => C.val)
  apply finite_energy_selection_varies Q hQ u v huv T ?_ a b hab
    (fun t => size (evalMat Q t)) ?_
  · intro C hC
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC
    exact C.property.1
  · intro t ht
    obtain ⟨C, hC, heq⟩ := hS (evalMat Q t) (Set.mem_image_of_mem _ ht)
    exact ⟨C.val, Finset.mem_image.mpr ⟨C, hC, rfl⟩, heq⟩

end NilBohr.ActualSizeColoring
