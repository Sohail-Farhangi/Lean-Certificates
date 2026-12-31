module

public import PCoeff.AxisDecision

/-! # Finite quantification of parameter predicates -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω ι : Type*} [MeasurableSpace Ω] {γ : ℝ → Ω}

theorem some_of {R : ι → Ω → Prop} {S : Set ι} (hs : S.Finite)
    (h : ∀ i ∈ S, Decided γ (R i)) :
    Decided γ (fun b ↦ ∃ i ∈ S, R i b) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simpa using decision γ False
  | @insert i S _ _ ih =>
    have h₁ := h i (mem_insert i S)
    have h₂ := ih fun _ hi ↦ h _ (mem_insert_of_mem _ hi)
    exact (h₁.or h₂).congr fun b ↦ by simp

theorem any_of [Finite ι] {R : ι → Ω → Prop}
    (h : ∀ i, Decided γ (R i)) : Decided γ (fun b ↦ ∃ i, R i b) := by
  simpa using some_of (R:=R) finite_univ (fun i _ ↦ h i)

theorem all_of [Finite ι] {R : ι → Ω → Prop}
    (h : ∀ i, Decided γ (R i)) : Decided γ (fun b ↦ ∀ i, R i b) := by
  exact (any_of (R:=fun i b ↦ ¬ R i b) (fun i ↦ (h i).not)).not.congr fun b ↦ by simp

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
