module

public import PMix.ObservationInvariant

/-! # Diagonal joining from recurrent recodings and countable heights -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Filter PMix.Variation
open scoped Topology
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


open PMix.Observation

theorem recurrent_diagonal [Countable K] {ν : Measure C.Pair} [IsFiniteMeasure ν]
    (ha : ν.map Prod.fst ≪ C.area) (hb : ν.map Prod.snd ≪ C.area)
    (vp : ∀ b, MeasurePreserving (Prod.map (C.V.move b) (C.V.move b)) ν ν)
    (he : C.VErgodic ν)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {j : ℕ → C.Pair → Y} (hj : ∀ i, Measurable (j i)) (h₀ : MeasurableEmbedding (j 0))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (ht : c 0 = 1)
    (hr : Returns (fun n ↦ discrepancy ν C.H.together (j n) (c n)))
    {D : Set ℝ} (hD : D.Countable) (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  apply C.height_law hb _ vp he hD hd
  exact invariant (H := C.H.together)
    (fun t ↦ (C.horizontal_meas t).prodMap (C.horizontal_meas t))
    (C.stable_of_heights ha hb he hD hd) hj h₀ hc ht hr

end Rows
end Board
end PMix.Sectors
