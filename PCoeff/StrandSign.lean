module

public import PCoeff.StrandFlip

/-! # Sign of the displacement of a terminal label -/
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


theorem negative (hp : p.Valid) (ht : p.top = A ++ [w]) (hx : ∀ i, 0 < x i)
    (hz : ∀ i, 0 < height p z i) : p.jump x w < 0 := by
  obtain ⟨B,C,hb,_⟩ := List.eq_append_cons_of_mem (hp.2.2 w).2
  have h : End p w B C := ⟨hp,⟨A,ht⟩,hb⟩
  rw [h.jump,neg_lt_zero]
  cases C with
  | nil =>
    have he := h.height z
    exact (hz w).not_ge (he.le.trans le_rfl) |>.elim
  | cons j C => exact add_pos_of_pos_of_nonneg (hx j) (spanLen_nonneg C hx)

theorem positive (hp : p.Valid) (ht : p.bottom = A ++ [w]) (hx : ∀ i, 0 < x i)
    (hz : ∀ i, 0 < height p z i) : 0 < p.jump x w := by
  have hh := negative (Shape.valid_turn hp) ht hx (z:=-z) (by rw [Mirror.vertical]; exact hz)
  simp only [Rows.jump,Shape.turn] at hh ⊢
  linarith

theorem cases_ends (he : Ends p w i) :
    ∃ A, p.top = A ++ [w] ∨ p.bottom = A ++ [w] := by
  obtain ⟨σ,A,B,rfl⟩ := he
  cases σ
  · exact ⟨A,Or.inl rfl⟩
  exact ⟨A,Or.inr rfl⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
