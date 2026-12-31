module

public import PCoeff.LineDigit
public import PCoeff.LineBounds
public import PCoeff.LineUnion

/-! # Only polynomially many itinerary intervals can contribute -/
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


def live (p : Rows (Fin k)) (D : Finset (List (Fin k))) (x : Fin k → ℝ)
    (L : List (Fin k)) (i : Fin k) :=
  D.filter fun w ↦ 0 < gain p L i w x

def capacity (p : Rows (Fin k)) (N : ℕ) := (2*limit p N+1)^k
def rate (p : Rows (Fin k)) (N : ℕ) := capacity p N * (limit p N + limit p N)

theorem starts (h : 0 < gain p L i w x) :
    beginAt p L i w x ∈ bit p L i w x := by
  exact ⟨le_rfl,sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _))⟩

theorem population (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hd : ∀ w, w ∈ D ↔ w ∈ eligible p v) (hL : L.length+1 ≤ fee p)
    (hn : ∀ w ∈ D, w.length ≤ N) (i : Fin k) :
    (live p D x L i).card ≤ capacity p N := by
  refine count_lines (beginAt p L i) (fun w hw ↦
    (bits p hL i (hn w (mem_filter.mp hw).1)).1) x ?_
  intro u hu w hw he
  obtain ⟨hu,ht⟩ := mem_filter.mp hu
  obtain ⟨hw,ht'⟩ := mem_filter.mp hw
  apply disjoint_words hp hx ((hd _).mp hu) ((hd _).mp hw) (starts ht)
  rw [he]
  exact starts ht'

theorem live_sum (p : Rows (Fin k)) (D : Finset (List (Fin k))) (x : Fin k → ℝ)
    (L : List (Fin k)) (i : Fin k) :
    ∑ w ∈ live p D x L i, gain p L i w x = ∑ w ∈ D, gain p L i w x := by
  refine sum_subset (filter_subset _ _) fun w hw he ↦ ?_
  exact le_antisymm (not_lt.mp fun h ↦ he (mem_filter.mpr ⟨hw,h⟩)) (le_max_right _ _)

end Pencil

end PMix.Fixed
