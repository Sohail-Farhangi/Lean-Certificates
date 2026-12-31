module

public import PCoeff.AxisPick

/-! # A logarithmic staircase as an integral on the unit interval -/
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


def slot (n m : ℕ) := Ico ((m:ℝ)/(n+1)) (((m:ℝ)+1)/(n+1))

theorem slot_pick (h : η ∈ Ico (0:ℝ) 1) (u : ℝ) (m : ℕ) :
    η ∈ slot (steps u) m ↔ pick η u = m := by
  have hh : 0 ≤ η * ((steps u:ℝ)+1) := mul_nonneg h.1 (by positivity)
  rw [slot,mem_Ico,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity),pick,Nat.floor_eq_iff hh]

theorem slot_sub (h : m ∈ Finset.range (n+1)) : slot n m ⊆ Ico (0:ℝ) 1 := by
  apply Ico_subset_Ico (by positivity)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact add_le_add_left (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp h)) _

theorem pick_range (h : η ∈ Ico (0:ℝ) 1) (u : ℝ) :
    pick η u ∈ Finset.range (steps u+1) := by
  have ht : η * ((steps u:ℝ)+1) < (steps u:ℝ)+1 := mul_lt_of_lt_one_left (by positivity) h.2
  rw [Finset.mem_range,pick,Nat.floor_lt (mul_nonneg h.1 (by positivity))]
  simpa using ht

theorem slot_vol (m n : ℕ) : volume.real (slot n m) = 1/((n:ℝ)+1) := by
  rw [slot,Real.volume_real_Ico,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
