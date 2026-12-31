module

public import PCoeff.InkAvoid

/-! # All one-letter itineraries are unique among legal positive itineraries -/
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

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem only (hs : Solitary r) (hr : Standard r) (h : Reach r p)
    (hx : ∀ o, 0 < x o) (hz : ∀ o, 0 < height p z o) (hf : follows p x U a b)
    (he : height p (vector U) = height p (Pi.single w 1)) : U = [w] := by
  have hp := h.valid hr.1
  have hv : height p (delta U w) = 0 := by
    change row p (vector U - _) = _
    rw [map_sub]; exact sub_eq_zero.mpr he
  have hg := roof_eq hp hv z
  change cost (height p z) U = _ at hg
  rw [dotProduct_single_one] at hg
  obtain ⟨ha,hb⟩ := count hp hz hv
  cases U with
  | nil =>
    simp [cost,vector,dotProduct] at hg
    exact ((hz w).ne hg).elim
  | cons i A =>
    cases A with
    | nil =>
      have hi : i = w := by
        apply hs p h
        intro y
        have hh := roof_eq hp hv y
        rwa [vector_one,dotProduct_single_one,dotProduct_single_one] at hh
      rw [hi]
    | cons j B =>
      have hB : B = [] := by
        rw [List.length_cons,List.length_cons] at ha
        exact List.length_eq_zero_iff.mp (by omega)
      subst B
      rw [show [i,j] = [i]++[j] from rfl,cost_add,cost_one,cost_one] at hg
      have hi : i ≠ w := by intro e; rw [e] at hg; linarith only [hg,hz j]
      have hj : j ≠ w := by intro e; rw [e] at hg; linarith only [hg,hz i]
      exact (avoid hs hr h hx hi hj hv (hb rfl).1 hf).elim

end Ink

end Hinge

end Prism
end PMix.Fixed
