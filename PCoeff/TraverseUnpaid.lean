module

public import PCoeff.TraverseCompare

/-! # Partition of a tower floor by the next label -/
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


def deny (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (i j : Fin k) (n : ℕ) : ℕ := if Accept p f (path l i j n) then 0 else 1

def unpaid (p r : Rows (Fin k)) (x f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (i j : Fin k) (n : ℕ) : Set ℝ :=
  if Accept p f (path l i j n) then ∅ else cross r x i j

theorem unpaid_part (p r : Rows (Fin k)) (x f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (i j : Fin k) (n : ℕ) :
    MeasurableSet (unpaid p r x f l i j n) ∧ unpaid p r x f l i j n ⊆ cross r x i j ∧
    volume.real (unpaid p r x f l i j n) = deny p f l i j n * volume.real (cross r x i j) := by
  unfold unpaid deny
  split
  · simp
  exact ⟨measurableSet_Ico.inter (measurableSet_Ico.preimage (Order.measurable_iet r x)),
    Subset.rfl,by simp⟩

theorem bad_cover (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hf : Rapid p r l f) (hn : n < (itinerary l i).length) :
    bad p r y x f i n = ⋃ j, unpaid p r x f l i j n := by
  obtain ⟨z,hz,ht⟩ := hf
  have hr := h.valid hp
  have hx := (h.width_iff.mp hw).1
  ext t
  rw [mem_iUnion]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨j,hj⟩ := hr.top_cover (hr.iet_mem hx ha)
    have hc : t ∈ cross r x i j := ⟨ha,hj⟩
    exact ⟨j,by rw [unpaid,ite_eq_right (mt (at_floor h hp hw hz (ht _) hn hc).mpr hb.2)]; exact hc⟩
  rintro ⟨j,hj⟩
  have hc := (unpaid_part ..).2.1 hj
  refine ⟨hc.1,h.level_base hp hw i n ⟨t,hc.1,rfl⟩,?_⟩
  intro hi
  rw [unpaid,ite_eq_left ((at_floor h hp hw hz (ht _) hn hc).mp hi)] at hj
  exact hj

end Traverse
end PMix.Fixed
