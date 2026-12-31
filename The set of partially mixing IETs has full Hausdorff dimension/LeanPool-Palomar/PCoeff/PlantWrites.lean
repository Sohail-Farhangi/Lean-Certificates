module

public import PCoeff.PlantPlace

/-! # Segments at arbitrary prescribed boundaries -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open PMix.Window Beds
variable {W : ℕ → Bundle α} {Y : ℤ → Bundle α} {ξ : ℕ → α} {v : ℕ → ℕ}


def Writes (W : ℕ → Bundle α) (ξ : ℕ → α) :=
  ∀ n, concat W n = word ξ (concat W n).length

theorem concat_add (W : ℕ → Bundle α) (b n : ℕ) :
    concat W (b+n) = concat W b ++ concat (fun i ↦ W (b+i)) n := by
  induction n with
  | zero => simp [concat]
  | succ n ih =>
    simp only [concat] at *
    rw [Nat.add_succ,List.range_succ,List.flatMap_append,ih,List.range_succ,List.flatMap_append]
    simp [List.append_assoc]

theorem concat_long (W : ℕ → Bundle α) (n : ℕ) : n ≤ (concat W n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [concat,List.range_succ,List.flatMap_append,List.length_append,
      List.flatMap_singleton,List.length_ofFn] at *
    exact Nat.add_le_add ih (W n).pos

theorem Writes.segment (h : Writes W ξ) (b n : ℕ) :
    let P := concat (fun i ↦ W (b+i)) n
    P = PMix.Window.segment ξ (concat W b).length P.length := by
  have hh := h (b+n)
  rw [concat_add,List.length_append,word_add] at hh
  rw [← h b] at hh
  exact List.append_cancel_left hh

end Plant


end Radial

end PMix.Fixed
