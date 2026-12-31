module

public import PCoeff.AbsoluteEnds

/-! # An interior symplectic pair for any non-flat standard order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)

include h
theorem Axis.inner_pair (he : A ≠ B) : ∃ i ∈ A, ∃ j ∈ A, form p i j ≠ 0 := by
  by_contra! hn
  have hd := h.1.1
  rw [h.2.2.1] at hd
  obtain ⟨i,hi,j,hj,hg⟩ := descent (List.nodup_append'.mp (List.nodup_cons.mp hd).2).1 h.perm he
  have hh (t : Fin k) : form p t i = form p t j := by
    by_cases ha : t = a
    · rw [ha,h.left_form (h.mid hi).1,h.left_form (h.mid hj).1]
    by_cases hb : t = b
    · rw [hb,h.right_form (h.mid hi).2,h.right_form (h.mid hj).2]
    rw [hn _ (h.mem ha hb).1 i hi,hn _ (h.mem ha hb).1 j hj]
  have hu : height p 1 i = height p 1 j := by
    rw [← applied]
    simp only [vecMul,dotProduct]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg ((1 : Fin k → ℝ) t * ·) (hh t)
  obtain ⟨hl,hr⟩ := hg 1 (fun _ ↦ one_pos)
  obtain ⟨h₁,h₂⟩ := h.positions hi 1
  obtain ⟨h₃,h₄⟩ := h.positions hj 1
  simp only [height_eq,Suspend.up,dn,Pi.one_apply] at hu hl h₁ h₂ h₃ h₄
  linarith only [hu,hl,hr,h₁,h₂,h₃,h₄]

end Order

end PMix.Fixed
