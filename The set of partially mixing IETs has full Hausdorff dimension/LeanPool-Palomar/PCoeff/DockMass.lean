module

public import PCoeff.DockCover
public import PCoeff.ShellReturn

/-! # Summing exact volume over all proper cuts -/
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


theorem partition (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J))
    (hp : Reach r p) (hf : MeasurableSet F) :
    volume (admissible p ∩ F) =
      ∑' d : Port r A J p, volume (d.cell ∩ F) := by
  have he : admissible p ∩ F =ᵐ[volume] ⋃ d : Port r A J p, d.cell ∩ F := by
    filter_upwards [cover C hs hc hp] with a ha
    apply propext
    constructor
    · rintro ⟨hx,hf⟩
      obtain ⟨d,hd⟩ := ha hx
      exact mem_iUnion.mpr ⟨d,hd,hf⟩
    intro h
    obtain ⟨d,hd,hf⟩ := mem_iUnion.mp h
    exact ⟨d.inside C hs hd,hf⟩
  rw [measure_congr he,measure_iUnion _ (fun d ↦ (d.open_cell C).measurableSet.inter hf)]
  exact fun _ _ hn ↦ (Port.disjoint C hc hs.1 hn).mono inter_subset_left inter_subset_left

end Dock
end PMix.Fixed
