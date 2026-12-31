module

public import PCoeff.TraverseUnpaid

/-! # Transition weights for missed floor counts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem by_label (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hf : Rapid p r l f) (hn : n < (itinerary l i).length) :
    volume.real (bad p r y x f i n) =
      ∑ j, (deny p f l i j n : ℝ) * volume.real (cross r x i j) := by
  rw [bad_cover h hp hw hf hn,
    measureReal_iUnion_fintype _ (fun j ↦ (unpaid_part _ _ _ _ _ _ j _).1)
      (fun j ↦ measure_ne_top_of_subset (((unpaid_part _ _ _ _ _ _ j _).2.1).trans
        inter_subset_left) (by simp [piece]))]
  · exact Finset.sum_congr rfl fun j _ ↦ (unpaid_part ..).2.2
  intro j j' hne
  apply Set.disjoint_left.mpr
  intro t ht hu
  have hr := h.valid hp
  exact hne (piece_unique (h.width_iff.mp hw).1 ((unpaid_part ..).2.1 ht).2
    ((unpaid_part ..).2.1 hu).2 (hr.2.2 _).1 (hr.2.2 _).1)

def costCount (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (i j : Fin k) := ∑ n ∈ Finset.range (itinerary l i).length, deny p f l i j n

theorem full_count (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hf : Rapid p r l f) :
    missed p y f = ∑ i, ∑ j,
      (costCount p f l i j : ℝ) * volume.real (cross r x i j) := by
  rw [count h hp hw hy]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [costCount,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range _)]
  exact Finset.sum_congr rfl fun n hn ↦ by_label h hp hw hf (Finset.mem_range.mp hn)

end Traverse
end PMix.Fixed
