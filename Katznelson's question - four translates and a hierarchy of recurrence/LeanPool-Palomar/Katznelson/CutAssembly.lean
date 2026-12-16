module
public import Katznelson.CutStats

/-! Sections 12–13, assembly of the minimal binary witness and the universal lower bound from finite inputs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {D : Archive} {L : ℕ → ℕ} {S : Set Profile}

/-- The conclusion of Theorem B for a family of finite colorings with
diagram data, the two color rules, common lags and uniform statistics.
All of these hypotheses refer to finite names or to the record schedule,
not to a pre-existing system with a specified boundary. -/
theorem limit_prescription (hS : IsClosed S) (hr : D.Repeats)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available D L η p)
    (d : Regular D u) (W : Schedule D L u) (H : Statistics u S) :
    Prescribes D.forbidden S := by
  let : MeasurableSpace (Stream V) := borel _
  have : BorelSpace (Stream V) := ⟨rfl⟩
  have : MetrizableSpace (Stream V) := metric_stream
  have : CompactSpace (Stream V) := compact_stream
  obtain ⟨C⟩ := core_exists (move V) u
  obtain ⟨J⟩ := labels C W H hS
  obtain ⟨ha,U,hU,hn,he⟩ := regular C d
  exact conclusion hS C.minimal (no_zero d) hr hη h J ha hU hn he

end Katznelson.Limit
end
