module

public import PCoeff.CoverExponent
public import PMix.SectionMap

/-! # Returning to the original order through countably many matrices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]

open Pressure
variable {α : Type} {G : Gauge α} {n m : ℕ} {p : ℝ}


open PMix.SectionMap

abbrev IntegralMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def realMat (M : IntegralMatrix d) : Matrix (Fin d) (Fin d) ℝ := M.map Int.cast

def reenter (s : Set (Space d)) := ⋃ M : IntegralMatrix d,
  project (realMat M) '' {x ∈ s | mass (realMat M) x ≠ 0}

theorem reenter_dim (s : Set (Space d)) : dimH (reenter s) ≤ dimH s := by
  have : Countable (IntegralMatrix d) := by
    change Countable (Fin d → Fin d → ℤ)
    infer_instance
  rw [reenter,dimH_iUnion]
  exact iSup_le fun M ↦ (dimH_project_le (s := {x ∈ s | mass (realMat M) x ≠ 0}) (A := realMat M) (fun _ hx ↦ hx.2)).trans (dimH_mono
    (fun _ hx ↦ hx.1))

theorem reenter_mem {x y : Space d} (M : IntegralMatrix d) (hx : x ∈ s)
    (hm : mass (realMat M) x ≠ 0) (he : project (realMat M) x = y) : y ∈ reenter s :=
  mem_iUnion.mpr ⟨M,x,⟨hx,hm⟩,he⟩

end Upper

end Radial

end PMix.Fixed
