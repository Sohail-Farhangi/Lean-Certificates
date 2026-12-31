module

public import PCoeff.TilesMass

/-! # Computing measures by zero-one transition tests -/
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

namespace Tiles
def tick (P : Fin k → Fin k → ℕ → Prop)
    (i j : Fin k) (n : ℕ) : ℕ := if ¬ P i j n then 0 else 1

def cell (r : Rows (Fin k)) (x : Fin k → ℝ) (P : Fin k → Fin k → ℕ → Prop)
    (i j : Fin k) (n : ℕ) : Set ℝ :=
  if ¬ P i j n then ∅ else cross r x i j

theorem cell_part (r : Rows (Fin k)) (x : Fin k → ℝ) (P : Fin k → Fin k → ℕ → Prop)
    (i j : Fin k) (n : ℕ) :
    MeasurableSet (cell r x P i j n) ∧ cell r x P i j n ⊆ cross r x i j ∧
    volume.real (cell r x P i j n) = tick P i j n * volume.real (cross r x i j) := by
  unfold cell tick
  split
  · simp
  exact ⟨measurableSet_Ico.inter (measurableSet_Ico.preimage (Order.measurable_iet r x)),
    Subset.rfl,by simp⟩


def ByCell (p r : Rows (Fin k)) (l : List (Arrow (Fin k))) (y x : Fin k → ℝ)
    (G : Set ℝ) (P : Fin k → Fin k → ℕ → Prop) :=
  ∀ ⦃i j n a⦄, n < (itinerary l i).length → a ∈ cross r x i j →
    ((p.iet y)^[n] a ∈ G ↔ P i j n)

variable {P : Fin k → Fin k → ℕ → Prop}

theorem bad_cover (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (ho : ByCell p r l y x G P) (hn : n < (itinerary l i).length) :
    bad p r y x G i n = ⋃ j, cell r x P i j n := by
  have hr := h.valid hp
  have hx := (h.width_iff.mp hw).1
  ext t
  rw [mem_iUnion]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨j,hj⟩ := hr.top_cover (hr.iet_mem hx ha)
    have hc : t ∈ cross r x i j := ⟨ha,hj⟩
    exact ⟨j,by rw [cell,ite_eq_right (not_not.mpr ((ho hn hc).mp hb))]; exact hc⟩
  rintro ⟨j,hj⟩
  have hc := (cell_part ..).2.1 hj
  refine ⟨hc.1,(ho hn hc).mpr ?_⟩
  by_contra hh
  rw [cell,ite_eq_left hh] at hj
  exact hj

theorem by_label (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (ho : ByCell p r l y x G P) (hn : n < (itinerary l i).length) :
    volume.real (bad p r y x G i n) =
      ∑ j, (tick P i j n : ℝ) * volume.real (cross r x i j) := by
  rw [bad_cover h hp hw ho hn,
    measureReal_iUnion_fintype _ (fun j ↦ (cell_part _ _ _ _ j _).1)
      (fun j ↦ measure_ne_top_of_subset (((cell_part _ _ _ _ j _).2.1).trans
        inter_subset_left) (by simp [piece]))]
  · exact Finset.sum_congr rfl fun j _ ↦ (cell_part ..).2.2
  intro j j' hne
  apply Set.disjoint_left.mpr
  intro t ht hu
  have hr := h.valid hp
  exact hne (piece_unique (h.width_iff.mp hw).1 ((cell_part ..).2.1 ht).2
    ((cell_part ..).2.1 hu).2 (hr.2.2 _).1 (hr.2.2 _).1)

def number (l : List (Arrow (Fin k))) (P : Fin k → Fin k → ℕ → Prop)
    (i j : Fin k) := ∑ n ∈ Finset.range (itinerary l i).length, tick P i j n

theorem full_count (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hs : G ⊆ base y) (hg : MeasurableSet G) (ho : ByCell p r l y x G P) :
    volume.real G = ∑ i, ∑ j,
      (number l P i j : ℝ) * volume.real (cross r x i j) := by
  rw [count h hp hw hy hs hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [number,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range _)]
  exact Finset.sum_congr rfl fun n hn ↦ by_label h hp hw ho (Finset.mem_range.mp hn)


end Tiles

end Traverse
end PMix.Fixed
