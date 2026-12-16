module
public import Katznelson.NilFour
public import Katznelson.NilGeometry
public import Katznelson.Literal

@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology NilBohr

/-- Theorem A. This is quantified over every point of every nilsystem,
not merely translations on a connected group or a minimal orbit closure. -/
theorem nil_four_translates :
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
      NilReturns R ∧ NilBohrRecurrent R ∧ IsClopen Y.one ∧
      (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
      (∃! μ : ProbabilityMeasure Y.states,
        MeasurePreserving (shift Y) (μ : Measure Y.states) μ) ∧
      Y.one.Nonempty ∧
      (⋃ i : Fin 4, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ ∧
      missed (shift Y) R Y.one := by
  obtain ⟨R,Y,⟨h0,hd,hb,hu,hf,ha⟩,hR⟩ := nil_four
  exact ⟨R,Y,h0,hd,hb,nil_geometric hR,hR,Y.clopen,dense_orbits Y,unique hu,ha.1,covers hf,
    misses h0 ha⟩

end Katznelson.Paper
end
