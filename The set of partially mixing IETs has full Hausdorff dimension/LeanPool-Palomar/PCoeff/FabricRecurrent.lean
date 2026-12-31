module

public import PCoeff.FabricOffsets
public import PCoeff.FabricVariation

/-! # Recurrent discrepancies force the diagonal on every separated nonflat sheet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (C : Sheet k)

open PMix.Variation PMix.Observation


variable (hn : ¬Order.Flat C.row) (hs : Edge.Separated C.row (height C.row C.z))
    (hx : Order.Distinct C.row C.b C.w C.d)
include hn hs hx

open PMix.Observation

theorem recurrent_diagonal {ν : Measure C.Pair} [IsFiniteMeasure ν]
    (ha : ν.map Prod.fst ≪ C.area) (hb : ν.map Prod.snd ≪ C.area)
    (vp : ∀ b, MeasurePreserving (Prod.map (C.V.move b) (C.V.move b)) ν ν)
    (he : C.VErgodic ν)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {j : ℕ → C.Pair → Y} (hj : ∀ i, Measurable (j i)) (h₀ : MeasurableEmbedding (j 0))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (ht : c 0 = 1)
    (hr : Returns (fun n ↦ discrepancy ν C.H.together (j n) (c n)))
    {D : Set ℝ} (hD : D.Countable) (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  obtain ⟨_,hZ,hz⟩ := C.displacement_set hs he hD hd
  obtain ⟨_,hf,hw⟩ := C.countable_graphs hZ hz
  apply C.graph_law hn hs hx _ vp hf hw
  exact invariant (H := C.H.together)
    (fun t ↦ (C.horizontal_meas t).prodMap (C.horizontal_meas t))
    (C.stable_of_countable ha hb hZ hz) hj h₀ hc ht hr

end Sheet

end Fabric

end PMix.Fixed
