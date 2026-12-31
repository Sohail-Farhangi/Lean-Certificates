module

public import PCoeff.ClockDirection
public import PCoeff.SourceFloor

/-! # Normalized evolution of auxiliary heights -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open PMix.SectionMap
variable {c d : ℝ}


theorem roll_height (h : Walk p l q) (hp : p.Valid) (x : Fin k → ℝ) :
    height q (act q l x) = roll l (height p x) := by
  change row q ((total q (undo l x))⁻¹ • undo l x) = _
  rw [map_smul,roll,project,mass,dual_apply,← undo_height h hp,total_eq]
  rfl

theorem height_mem (hx : x ∈ baseSet p) : height p x ∈ simplex k :=
  ⟨height_nn hx.1,(total_eq p x).symm.trans hx.2⟩

theorem start [NeZero k] (l : List (Arrow (Fin k)))
    (hx : x ∈ baseSet p) (ha : ∀ i, 0 < height p x i) :
    ∃ d : ℝ, 0 ≤ d ∧ Close (height p x) (direction l) d := by
  let f := fun i ↦ min (height p x i) (direction l i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hh := lt_min (ha j) (direction_pos l j)
  exact ⟨_,mul_self_nonneg _,close_of_floor (height_mem hx) (direction_mem l) hh
    (fun i ↦ (hj i (mem_univ _)).trans (min_le_left _ _))
    (fun i ↦ (hj i (mem_univ _)).trans (min_le_right _ _))⟩

end Clock

end PMix.Fixed
