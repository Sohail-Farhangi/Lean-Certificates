module

public import IET.GainsBackward
public import IET.HierarchyStrip

/-!
# Backward products and their limits

Each earlier source has its own clock and weight data. The entries of
the terminal matrix measure are recovered by weak limits tested on
characters, allowing finite averages. The strip is deduced both for
this matrix and for its density.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary IET.Prefix Filter MeasureTheory
open scoped Topology

variable {Γ Δ β ι κ : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
  [Fintype ι] [DecidableEq ι]

/-- A backward word product, allowing an arbitrary twist and a pair of
parent-dependent normalization factors incorporated in the weights. -/
structure Source (Δ ι κ : Type*) [AddCommGroup Δ] (r : Γ →+ ℝ) (H : ℝ) where
  g : ι → Δ
  words : κ → List ι
  weights : κ → κ → ι → ℂ
  E : Δ →+ Γ
  w : Δ → ℂ
  R : Δ →+ ℝ
  b : ℝ
  positive : 0 < b
  letters : ∀ a, 0 < R (g a)
  clock : ∀ v, R v = b * r (E v)
  roofs : ∀ k, R (gain g (words k)) ≤ b * H

variable {r : Γ →+ ℝ} {H : ℝ}

def Source.array (S : Source Δ ι κ r H) (t : Γ) : Matrix κ κ ℂ :=
  Matrix.of fun k l =>
    (pushSeries S.E S.w (backward S.g S.words S.weights k l)).coeff t

theorem Source.strip (S : Source Δ ι κ r H) (t : Γ) (k l : κ)
    (ht : S.array t k l ≠ 0) : |r t| ≤ H :=
  backward_strip _ _ _ _ _ _ _ _ _ S.positive S.letters S.clock S.roofs k l t ht

/-- The only limit assumption is made on the *whole* matrix measure,
not on its absolutely continuous part. -/
structure Past (β Δ ι : Type*) [AddCommGroup Δ] [Fintype ι] [DecidableEq ι]
    (r : Γ →+ ℝ) (H : ℝ) (μ : Measure (Phase Γ))
    (J : Phase Γ → Matrix κ κ ℂ) where
  source : β → Source Δ ι κ r H
  terms : ℕ → Finset β
  weight : ℕ → β → ℂ
  limit : ∀ t k l, Tendsto (fun n => ∑ a ∈ terms n, weight n a * (source a).array t k l)
    atTop (𝓝 (matrixCoeff μ J t k l))

variable {μ ν : Measure (Phase Γ)} {J : Phase Γ → Matrix κ κ ℂ}

theorem Past.strip (S : Past β Δ ι r H μ J) :
    ∀ t, matrixCoeff μ J t ≠ 0 → |r t| ≤ H :=
  strip_of_averaged_limits r H (fun a => (S.source a).array) (fun a => (S.source a).strip)
    S.terms S.weight (matrixCoeff μ J) S.limit

theorem Past.density_strip [Countable Γ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant] (S : Past β Δ ι r H μ J) (hH : 0 ≤ H)
    (hi : ∀ i j, Integrable (fun χ => J χ i j) μ) :
    ∀ t, matrixCoeff ν (densityMatrix μ ν J) t ≠ 0 → |r t| ≤ H :=
  densityMatrix_strip r hH hi S.strip

end IET.Hierarchy

end
