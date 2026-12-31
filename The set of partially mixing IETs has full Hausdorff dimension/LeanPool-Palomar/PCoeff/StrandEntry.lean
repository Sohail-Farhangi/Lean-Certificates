module

public import PCoeff.StrandSame

/-! # An end-letter jump cannot fit the entry margin -/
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


theorem left_size (hp : p.Valid) (ht : p.top = A ++ [w]) (hx : ∀ i, u ≤ x i)
    (hu : 0 < u) (hz : ∀ i, 0 < height p z i) : u ≤ |p.jump x w| := by
  have hx' := fun i ↦ hu.trans_le (hx i)
  have hh := negative hp ht hx' hz
  obtain ⟨B,C,hb,_⟩ := List.eq_append_cons_of_mem (hp.2.2 w).2
  have h : End p w B C := ⟨hp,⟨A,ht⟩,hb⟩
  rw [abs_of_neg hh,h.jump,neg_neg]
  cases C with
  | nil => rw [h.jump] at hh; simp [spanLen] at hh
  | cons j C => exact (hx j).trans (le_add_of_nonneg_right (spanLen_nonneg C hx'))

theorem entry_size (hp : p.Valid) (he : Ends p w i) (hx : ∀ i, u ≤ x i)
    (hu : 0 < u) (hz : ∀ i, 0 < height p z i) : u ≤ |p.jump x w| := by
  obtain ⟨A,ha|ha⟩ := cases_ends he
  · exact left_size hp ha hx hu hz
  have hh := left_size (Shape.valid_turn hp) ha hx hu (z:=-z) (by rw [Mirror.vertical]; exact hz)
  rwa [Rows.jump,Shape.turn,abs_sub_comm] at hh

end Strand

end Hinge

end Prism
end PMix.Fixed
