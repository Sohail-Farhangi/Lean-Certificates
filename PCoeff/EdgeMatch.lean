module

public import PCoeff.EdgeExcursion

/-! # Exact correspondence of marked paths on the induced base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


/-- A nonempty forward path in a specified absolute class. -/
def Match (p : Rows (Fin k)) (x v : Fin k → ℝ) (a b : ℝ) :=
  ∃ w : List (Fin k), w ≠ [] ∧ follows p x w a b ∧ height p (vector w - v) = 0

theorem unfold_ne (l : List (Arrow (Fin k))) (hw : w ≠ []) : unfoldPath l w ≠ [] := by
  cases w with
  | nil => contradiction
  | cons i w =>
    intro he
    have hh := List.length_eq_zero_iff.mpr he
    change (itinerary l i ++ unfoldPath l w).length = 0 at hh
    rw [List.length_append] at hh
    have := itinerary_pos l i
    omega

theorem correspondence (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (ha : a ∈ base y) (hb : b ∈ base y) :
    Match p x (product ℝ l *ᵥ v) a b ↔ Match q y v a b := by
  constructor
  · rintro ⟨w,hw,hf,hv⟩
    obtain ⟨u,rfl,hu⟩ := descend h hp hx ha hb hf
    rw [unfold_vector,← mulVec_sub] at hv
    refine ⟨u,fun hu ↦ hw (by rw [hu]; rfl),hu,?_⟩
    rw [height_walk h hp,hv,zero_vecMul]
  rintro ⟨w,hw,hf,hv⟩
  refine ⟨_,unfold_ne l hw,lift h hp hx hf,?_⟩
  rw [unfold_vector,← mulVec_sub]
  exact ker_walk h hp hv

end Edge

end PMix.Fixed
