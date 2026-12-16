module
public import Katznelson.ShearReturn

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

open NilBohr.NilSystems
open scoped Topology Manifold ContDiff
variable {k : ℕ}

abbrev integer (k : ℕ) := (lattice k).comap (normal k)
abbrev X (k : ℕ) := Multiplicative (V k) ⧸ integer k

theorem integer_discrete (k : ℕ) : DiscreteTopology (integer k) := by
  let : DiscreteTopology (lattice k) := discrete _
  let p := (normal k).subgroupComap (lattice k)
  rw [discreteTopology_iff_isOpen_singleton_one]
  have hc : Continuous p :=
    ((normal_open k).continuous.comp continuous_subtype_val).subtype_mk _
  have he : ({1} : Set (integer k)) = p ⁻¹' {1} := by
    ext x
    exact ⟨fun h => by rw [show x = 1 from h];exact map_one p,
      fun h => Subtype.ext ((normal_open k).injective (congrArg Subtype.val (show p x = 1 from h)))⟩
  rw [he];exact (isOpen_discrete _).preimage hc

end Katznelson.Steps.Skew
end
