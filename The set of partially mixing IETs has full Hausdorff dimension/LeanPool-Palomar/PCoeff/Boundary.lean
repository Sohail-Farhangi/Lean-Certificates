module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.GCongr

/-! # A finite convolution squeeze for safe and necessary windows -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open Finset

/-- A long unsafe word is charged to a centered subwindow touching an end.
The factor for the two choices of end is included in f. -/
structure Boundary (A B f : ℕ → ℝ) : Prop where
  empty : A 0 = B 0
  safe : ∀ n, B n ≤ A n
  pos : ∀ n, 0 < B n
  append : ∀ m n, B m * B n ≤ B (m+n)
  bad : ∀ n, A n - B n ≤ ∑ j ∈ range ((n+1)/2), f j * A (n - (2*j+1))
  nonneg : ∀ j, 0 ≤ f j
  cost : ∀ N, ∑ j ∈ range N, f j / B (2*j+1) ≤ 1/2

end Pressure
end PMix.Fixed
