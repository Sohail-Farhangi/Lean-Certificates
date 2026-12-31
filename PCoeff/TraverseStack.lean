module

public import PCoeff.TraverseFloor

/-! # Exact disjoint summation through a single tower -/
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


def stack (p r : Rows (Fin k)) (l : List (Arrow (Fin k))) (y x f : Fin k → ℝ) (i : Fin k) :=
  ⋃ n ∈ Finset.range (itinerary l i).length, patch p r y x f i n

theorem stack_mass (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (f : Fin k → ℝ) (i : Fin k) :
    MeasurableSet (stack p r l y x f i) ∧
      μ.real (stack p r l y x f i) =
        ∑ n ∈ Finset.range (itinerary l i).length, volume.real (bad p r y x f i n) := by
  have hh (n) (hn : n ∈ Finset.range (itinerary l i).length) :=
    floor_mass h hp hw hy f (Finset.mem_range.mp hn)
  refine ⟨(Finset.range _).measurableSet_biUnion fun n hn ↦ (hh n hn).1,?_⟩
  rw [stack,measureReal_biUnion_finset _ (fun n hn ↦ (hh n hn).1)]
  · exact Finset.sum_congr rfl fun n hn ↦ (hh n hn).2
  intro a ha b hb hne
  exact (h.level_disjoint hp hw (i:=i) (j:=i) (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb) (by simpa using hne)).mono (floor_sub ..) (floor_sub ..)

end Traverse
end PMix.Fixed
