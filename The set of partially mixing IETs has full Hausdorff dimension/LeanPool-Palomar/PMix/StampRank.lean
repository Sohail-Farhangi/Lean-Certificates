module

public import PMix.StampFloor

/-! # Reading the old tower level from a chart coordinate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}


def rankAt (S : ℝ) (p : Plane) := ⌊S*p.2⌋₊

theorem mrank (S : ℝ) : Measurable (rankAt S) := (measurable_const.mul measurable_snd).nat_floor

theorem located (hx : Normalized x) (hp : p ∈ squareUnit) :
    ∃ i a, a < (itinerary V.word i).length ∧ p.1 ∈ V.floorSet i a :=
  V.path.reach (even_valid _) V.cut (by rw [base,hx.2]; exact hp.1)

theorem scan_rank (hx : Normalized x) (H : 0 < total h)
    (ha : a < (itinerary V.word i).length) (hp : p.1 ∈ V.floorSet i a)
    (hy : p.2 ∈ Ico (0:ℝ) 1) : rankAt (total h) (V.scan p) = a := by
  rw [rankAt,(V.scan_floor hx H ha hp hy).2,flat_floor hy]

theorem read_label (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit)
    (hi : (V.scan p).1 ∈ piece (reversal (n+1)).top (total h • V.width) i) :
    rankAt (total h) (V.scan p) < (itinerary V.word i).length ∧
      p.1 ∈ V.floorSet i (rankAt (total h) (V.scan p)) := by
  obtain ⟨j,a,ha,he⟩ := V.located hx hp
  have hj := (V.scan_floor (p := p) hx H ha he hp.2).1
  have hl := reversal_valid (n+1)
  have e := piece_unique (fun t ↦ show 0 < (total h • V.width) t from
    mul_pos H (V.positive _)) hi hj (hl.2.2 i).1 (hl.2.2 j).1
  rw [e,V.scan_rank hx H ha he hp.2]
  exact ⟨ha,he⟩

end Stage
end PMix.Reversal
