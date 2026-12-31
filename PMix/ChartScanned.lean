module

public import PMix.ChartSlice

/-! # A slice formula in the area-normalized chart -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem scan_slice (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit)
    (hm : m ≤ (itinerary V.word i).length) :
    p.1 ∈ ⋃ a ∈ Finset.range m, V.floorSet i a ↔
    V.scan p ∈ sliceAt (total h • V.width) i ((total h)⁻¹*m) := by
  obtain ⟨hu,he⟩ := V.right_flat hx hp
  have hk := V.flat_slice hx hu hm
  rw [he] at hk
  rw [hk]
  change _ ↔ total h * (V.unflat p).1 ∈ piece (reversal (n+1)).top (total h • V.width) i ∧
    (total h)⁻¹ * (V.unflat p).2 ∈ Ico 0 ((total h)⁻¹*m)
  simp only [sliceAt,mem_prod,piece_smul H,mem_Ico,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr H),mul_lt_mul_iff_right₀ (inv_pos.mpr H)]

end Stage
end PMix.Reversal
