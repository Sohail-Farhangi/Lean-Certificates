module

public import PMix.TrueChart

/-! # Translation to the old floor, with the fractional parameter unchanged -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem floor_short {y : ℝ} (hy : y ∈ Ico 0 (h i)) :
    ⌊y⌋₊ < (itinerary V.word i).length := by
  rw [← Nat.cast_lt (α := ℝ),V.length]
  exact (Nat.floor_le hy.1).trans_lt hy.2

theorem flattened (hx : Normalized x)
    (hp : p.1 ∈ piece (reversal (n+1)).top V.width i) (hy : p.2 ∈ Ico 0 (h i)) :
    (flatten x p).1 ∈ V.floorSet i ⌊p.2⌋₊ ∧ flatten x p ∈ squareUnit := by
  have he : (flatten x p).1 ∈ V.floorSet i ⌊p.2⌋₊ :=
    ⟨p.1,hp,by rw [even_iet]; rfl⟩
  have hu := V.path.level_base (even_valid _) V.cut _ _ he
  rw [base,hx.2] at hu
  refine ⟨he,hu,sub_nonneg.mpr (Nat.floor_le hy.1),?_⟩
  change p.2 - (⌊p.2⌋₊:ℝ) < 1
  linarith [Nat.lt_floor_add_one p.2]

theorem forward (hx : Normalized x) : MapsTo (flatten x) (domain V.width h) squareUnit := by
  rintro p ⟨i,hi,hy⟩
  exact (V.flattened hx hi hy).2

theorem flat_shift (hp : p.1 ∈ piece (reversal (n+1)).top V.width i)
    (hq : q.1 ∈ piece (reversal (n+1)).top V.width i)
    (hm : m ≤ (itinerary V.word i).length) :
    climb x m p.1 - climb x m q.1 = p.1-q.1 := by
  have he := V.path.shift (even_valid _) V.cut hq hp hm
  rw [even_iet] at he
  exact he

end Stage
end PMix.Reversal
