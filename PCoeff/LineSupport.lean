module

public import PCoeff.LineLive
public import PCoeff.LineSum

/-! # A supporting linear-piece sum at every positive vector -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}

open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))}


def shareAt (p : Rows (Fin k)) (v : Fin k → ℝ) (L : List (Fin k)) (i : Fin k)
    (x : Fin k → ℝ) := share (good p x v (p.jump x ⬝ᵥ v)) (piece L x i)

theorem lower_support (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p) (i : Fin k) :
    ∃ F, Line (rate p N) F ∧ shareAt p v L i x = F x ∧
      ∀ y, (∀ j, 0 < y j) → F y ≤ shareAt p v L i y := by
  let D := (finite_eligible hp v).toFinset
  have hd : ∀ w, w ∈ D ↔ w ∈ eligible p v := fun _ ↦ Set.Finite.mem_toFinset _
  have hl : ∀ w ∈ D, w.length ≤ N := fun w hw ↦ hn w ((hd w).mp hw)
  have hm := population hp hx hd hL hl i
  refine ⟨_,line_total (gain p L i) (fun w hw ↦
    gains p hL i (hl w (mem_filter.mp hw).1)) hm,?_,?_⟩
  · rw [shareAt,total_gain hp hx hd]; exact (live_sum p D x L i).symm
  intro y hy
  rw [shareAt,total_gain hp hy hd]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ le_max_right _ _)

end Pencil

end PMix.Fixed
