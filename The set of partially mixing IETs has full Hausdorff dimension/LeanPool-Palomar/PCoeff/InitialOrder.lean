module

public import PCoeff.StandardReach
public import PCoeff.Partition
public import Mathlib.Data.List.Sort

/-! # The labelled standard section associated with each contributing order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


variable (π : Equiv.Perm (Fin k))
def initial : Rows (Fin k) := ⟨List.finRange k, (List.finRange k).map π.symm⟩

theorem valid : (initial π).Valid := by
  refine ⟨List.nodup_finRange k,(List.nodup_finRange k).map π.symm.injective,fun j ↦
    ⟨List.mem_finRange j, List.mem_map.mpr ⟨π j,List.mem_finRange _,π.symm_apply_apply _⟩⟩⟩

theorem initial_iet (y : Fin k → ℝ) : (initial π).iet y = exchange π y := by
  apply (valid π).iet_eq_exchange
  · exact (List.sortedLT_finRange k).pairwise
  change ((List.finRange k).map π.symm).Pairwise _
  rw [List.pairwise_map]
  simpa using (List.sortedLT_finRange k).pairwise

theorem representative (hk : 2 ≤ k) (hπ : Relevant π) :
    ∃ r, Suspend.Standard r ∧ Reach r (initial π) := by
  obtain ⟨x,hx,h⟩ := hπ
  rw [← initial_iet π] at h
  obtain ⟨r,⟨l,hl⟩,hr⟩ := standard_reach hk (valid π) (irreducible (valid π) hx h)
  exact ⟨r,hr,hl.reverse⟩

end Order

end PMix.Fixed
