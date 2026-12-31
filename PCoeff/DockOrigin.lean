module

public import PCoeff.DockAngular
public import PCoeff.DockGauge

/-! # Exact correspondence between an intermediate event and its origin -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}


theorem Port.origin_eq (d : Port r A J p) (C : Return.Cut r A J) (hs : Standard r)
    (hf : Event F) :
    shift d.start ⁻¹' Shell.strip (d.cell ∩ unit p F) d.anchor =
      rawLift r A J (d.event F) := by
  ext a
  rw [mem_preimage,Shell.strip,mem_inter_iff,mem_preimage,d.anchor_shift,
    mem_inter_iff,d.move]
  simp only [unit,mem_ofPred_eq,shift,shift_area d.left hs.1]
  constructor
  · rintro ⟨⟨⟨hx,hz⟩,hF,h₀,h₁⟩,hb⟩
    have hn : a.2 ≠ 0 := by
      intro hh
      simp [hh,pairing] at h₀
    obtain ⟨hu,hu'⟩ := width_dir C (segment_start C d.gap hx)
    obtain ⟨hv,hv'⟩ := enter C hs hz hn
    exact ⟨⟨hu,hv,(d.raw_event hf hu' hv').2 ⟨hx,hF⟩,hu',hv',h₁⟩,hb⟩
  rintro ⟨⟨hu,hv,hg,hu',hv',h₁⟩,hb⟩
  obtain ⟨hx,hF⟩ := (d.raw_event hf hu' hv').1 hg
  exact ⟨⟨⟨hx,leave C hs hv hv'⟩,hF,positive_area C hs hu hv hu' hv',h₁⟩,hb⟩

end Dock
end PMix.Fixed
