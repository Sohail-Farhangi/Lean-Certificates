module
public import Revision.XWPeriod

/-! A finite set of residues carries all the values of a periodic phase. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {G : Type} {f : ℤ → G} {d : ℕ} {h a : ℤ}

theorem Cycles.finite (hc : Cycles f) : (Set.range f).Finite := by
  obtain ⟨m,hm,h⟩ := hc
  apply ((Set.finite_Ico (0:ℤ) m).image f).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨i % m,⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,?_⟩
  have ht := h.int_mul (i/m) (i % m)
  rw [Int.cast_id,mul_comm _ m,Int.emod_add_mul_ediv] at ht
  exact ht.symm


end Katznelson.Lifting.Averaging.Phase
end
