module

public import PMix.ChartDelay

/-! # The planar test rectangles at a finite stage -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

def sliceAt (w : Row (n+2)) (i : Fin (n+2)) (y : ℝ) : Set Plane :=
  piece (reversal (n+1)).top w i ×ˢ Ico 0 y

theorem slice_meas (w : Row (n+2)) (i : Fin (n+2)) (y : ℝ) :
    MeasurableSet (sliceAt w i y) := measurableSet_Ico.prod measurableSet_Ico

namespace Stage
variable (V : Stage x h σ) {i : Fin (n+2)} {m : ℕ}

theorem flat_slice (hx : Normalized x) (hp : p ∈ domain V.width h)
    (hm : m ≤ (itinerary V.word i).length) :
    (flatten x p).1 ∈ ⋃ a ∈ Finset.range m, V.floorSet i a ↔ p ∈ sliceAt V.width i m := by
  obtain ⟨j,hj,hy⟩ := hp
  have hk := (V.flattened hx hj hy).1
  simp only [mem_iUnion,Finset.mem_range,sliceAt,mem_prod,mem_Ico]
  constructor
  · rintro ⟨a,ha,he⟩
    have heq : (j,⌊p.2⌋₊) = (i,a) := Classical.byContradiction fun h₀ ↦ disjoint_left.mp
      (V.path.level_disjoint (even_valid _) V.cut (V.floor_short hy) (ha.trans_le hm) h₀) hk he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact ⟨hj,hy.1,(Nat.floor_lt hy.1).mp ha⟩
  rintro ⟨hi,_,hh⟩
  have hv := reversal_valid (n+1)
  have he := piece_unique V.positive hj hi (hv.2.2 j).1 (hv.2.2 i).1
  subst j
  exact ⟨_,(Nat.floor_lt hy.1).mpr hh,hk⟩

end Stage
end PMix.Reversal
