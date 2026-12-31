module

public import PMix.VariationInterior
public import PMix.VariationLift

/-! # Small horizontal translates of a joining with countably many offsets -/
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


variable {ν : Measure C.Pair} [IsFiniteMeasure ν]

theorem stable_of_countable (ha : ν.map Prod.fst ≪ C.area)
    (hb : ν.map Prod.snd ≪ C.area)
    {D : Set Plane} (hD : D.Countable) (hd : ∀ᵐ p ∂ν, C.delta p ∈ D) :
    Stable ν (fun t ↦ Prod.map (C.H.move t) (C.H.move t)) := by
  have h₁ : QuasiMeasurePreserving Prod.fst ν C.area := ⟨measurable_fst,ha⟩
  have h₂ : QuasiMeasurePreserving Prod.snd ν C.area := ⟨measurable_snd,hb⟩
  apply stable_lift C.address_embed
    (fun t ↦ (C.horizontal_meas t).prodMap (C.horizontal_meas t))
    (fun t ↦ (slide t).continuous.measurable) (slide_stable (C.address_ac ha hD hd))
  filter_upwards [h₁.ae C.interior_ae,h₂.ae C.interior_ae] with p hx hy
  exact C.pair_slide hx hy

/-- Given vertical ergodicity, countability in the vertical coordinate alone is enough. -/
theorem stable_of_heights (ha : ν.map Prod.fst ≪ C.area)
    (hb : ν.map Prod.snd ≪ C.area)
    (he : C.VErgodic ν) {D : Set ℝ} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    Stable ν (fun t ↦ Prod.map (C.H.move t) (C.H.move t)) := by
  obtain ⟨_,hs,hh⟩ := C.displacement_set he hD hd
  exact C.stable_of_countable ha hb hs hh

end Rows
end Board
end PMix.Sectors
