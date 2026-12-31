module

public import PCoeff.CordSum
public import PCoeff.CordCensus

/-! # A change of cumulative counts acts on the kernel by recoloring -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}


open Finset

theorem prefix_down (hn : (A ++ B).Nodup) (hh : ∀ i, i ∈ A++B) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece (A ++ B) x (F' i)) :
    ∀ i ∈ Finset.univ.filter (fun i ↦ F' i ∈ A), ∀ j, Y j ≤ Y i →
      j ∈ Finset.univ.filter (fun j ↦ F' j ∈ A) := by
  intro i hi j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases List.mem_append.mp (hh (F' j)) with h|h
  · exact h
  have hle := (List.pairwise_append.mp (order_pieces hx hn)).2.2
    _ (Finset.mem_filter.mp hi).2 _ h
  exact ((ha i).2.not_ge (hle.trans ((ha j).1.trans hj))).elim

theorem transform_prefix (hn : (A ++ B).Nodup) (hh : ∀ i, i ∈ A++B)
    (hx : ∀ i, 0 < x i) (ha : ∀ i, Y i ∈ piece (A++B) x (F' i))
    (hy : Function.Injective Y)
    (he : ∀ i, g i = φ (acc Y f (Y i)) - φ (acc Y f (Y i) - f i)) :
    spanLen A (census F' g) = φ (spanLen A (census F' f)) - φ 0 := by
  rw [prefix_sum (List.nodup_append.mp hn).1,prefix_sum (List.nodup_append.mp hn).1]
  exact integrate hy (prefix_down hn hh hx ha) he

end Thread

end Hinge

end Prism
end PMix.Fixed
