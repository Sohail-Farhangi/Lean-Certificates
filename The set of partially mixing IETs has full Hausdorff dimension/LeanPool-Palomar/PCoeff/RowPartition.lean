module

public import PMix.Geometry
public import PMix.LevelMass

/-! # Partitions associated with labelled rows -/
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


open scoped Function
theorem partition_piece (hx : Normalized x) (h : A.Nodup) (hc : ∀ j, j ∈ A) :
    Pairwise (Disjoint on (piece A x)) ∧ (⋃ i, piece A x i) = Ico 0 1 := by
  constructor
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (piece_unique hx.1 hi hj (hc i) (hc j))
  have hv : spanLen A x = 1 := (spanLen_full h hc _).trans hx.2
  have hb : base x = Ico 0 1 := by rw [base,hx.2]
  apply Set.Subset.antisymm
  · rw [← hb]
    exact iUnion_subset fun i ↦ piece_subset_base h hc hx.1 i
  intro t ht
  rw [← hv] at ht
  obtain ⟨j,_,hj⟩ := piece_exists h ht
  exact Set.mem_iUnion.mpr ⟨j,hj⟩

theorem piece_preimage (x : Fin k → ℝ) (i : Fin k) (p : Rows (Fin k)) :
    (fun t ↦ t + (position p.bottom x i - position p.top x i)) ⁻¹' piece p.bottom x i =
      piece p.top x i := by
  unfold piece
  rw [Set.preimage_add_const_Ico, ← sub_add_eq_add_sub, sub_sub_cancel]

end Order

end PMix.Fixed
