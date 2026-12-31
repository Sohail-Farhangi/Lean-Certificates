module

public import PMix.TraceFits
public import PMix.TraceShared
public import PMix.TraceVaries

/-! # A strip criterion without convolution -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Trace PMix.RoofMap
variable {ι α : Type*} [Nonempty α]

variable [Countable K] [Countable ι] [MeasurableSpace α] [MeasurableSpace.CountablySeparated α]
  [TopologicalSpace α] [T2Space α] {f : C.Points → α}

theorem strip_offsets (he : C.VErgodic ν)
    (vp : ∀ b, MeasurePreserving (C.V.together.move b) ν ν)
    (tag : Strip B.w → ι) (G : ι → ℝ → α)
    (hs : ∀ p, f p = G (tag p.val.1) p.val.2) (hf : Measurable f)
    (hc : ∀ᵐ p ∂ν, Continuous (fun t ↦ f (C.V.move t p.1)) ∧
      Continuous (fun t ↦ f (C.V.move t p.2)))
    (hn : ¬ ∃ c, ∀ᵐ p ∂ν, f p.1 = c)
    (h : ∀ᵐ p ∂ν, f p.1 = f p.2) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ p ∂ν, C.dy p ∈ D := by
  refine C.heights_from_trace he (G := showTape (K := K) G)
    (F := fun u t ↦ f (C.V.move t u)) ?_ (C.varies he hf hn)
  filter_upwards [hc,C.common_orbits vp hc h] with p hp hh
  exact ⟨C.fits_vertical tag G hs _,C.fits_vertical tag G hs _,hh,hp.1⟩

end PMix.Sectors.Board.Rows
