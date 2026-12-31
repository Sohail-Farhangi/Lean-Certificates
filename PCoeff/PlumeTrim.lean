module

public import PCoeff.PlumePanel

/-! # Uniform conditions on normalized coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

namespace Plan
variable (P : Plan k)

structure Trim (p : Rows (Fin k)) (t : ℝ) (x z : Fin k → ℝ) : Prop where
  win : |x P.win| ≤ 4 ∧ |z P.win| ≤ 4
  main : |x P.main| ≤ 4 ∧ |z P.main| ≤ 4
  pivot : |z P.pivot| ≤ 4
  rare : ∀ m ∈ P.rare, |x P.pivot| ≤ |x m| ∧ |x m| ≤ 4
  sum : |gather P.rest z| ≤ 8
  each : ∀ m, m ∈ P.outer → m ≠ P.pivot → |x m| * |z m| ≤ 1
  flags : ∀ m ∈ P.rest, |x m| * |position p.top (P.lift t z) m| ≤ t ∧
    |x m| * |position p.bottom (P.lift t z) m| ≤ t

variable {P : Plan k}

theorem Trim.pair (h : P.Trim p t x z) (m : Fin k) :
    |x m| ≤ 4 ∧ |z m| ≤ 4 ∨ |x m| * |z m| ≤ 1 := by
  by_cases h₀ : m = P.win
  · subst m; exact Or.inl h.win
  by_cases h₁ : m = P.main
  · subst m; exact Or.inl h.main
  by_cases h₂ : m = P.pivot
  · subst m; exact Or.inl ⟨(h.rare _ P.mem).2,h.pivot⟩
  exact Or.inr (h.each m ((P.outer_at _).mpr ⟨h₁,h₀⟩) h₂)

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
