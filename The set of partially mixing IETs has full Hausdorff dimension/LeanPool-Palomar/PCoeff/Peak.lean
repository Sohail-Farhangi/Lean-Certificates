module

public import PCoeff.Scale
public import PCoeff.Cofinal
public import PCoeff.MarkedOrders

/-! # Only orders with the full union dimension matter at small levels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

namespace Peak

def Full (π : Equiv.Perm (Fin k)) :=
  dimH (lengths π false hasPM) = ((k-1 : ℕ) : ℝ≥0∞)

theorem relevant (hk : 4 ≤ k) (h : Full π) : Relevant π := by
  have hp : 0 < dimH (lengths π false hasPM) := by
    rw [h]
    exact_mod_cast (show 0 < k-1 by omega)
  have he : (lengths π false hasPM).Nonempty := by
    by_contra! he
    rw [he,dimH_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,hx,_,hm⟩ := he
  exact ⟨x,hx,hm⟩

theorem dominates (hk : 4 ≤ k) (π : Equiv.Perm (Fin k)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), P k false u ≤ dimH (lengths π false (pm u)) → Full π := by
  by_cases hh : Full π
  · exact .of_forall fun _ _ ↦ hh
  have hle : dimH (lengths π false hasPM) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by
    rw [← (PMix.theoremA k hk false).2,dimension_eq]
    exact le_iSup (fun p ↦ dimH (lengths p false hasPM)) π
  have ht := lt_of_le_of_ne hle hh
  filter_upwards [(P_limit hk false).eventually (lt_mem_nhds ht),unit_small] with u hu he h
  exact (hu.not_ge (h.trans (dimH_mono fun x hx ↦ ⟨hx.1,hx.2.1,u,he.1,he.2,hx.2.2⟩))).elim

abbrev Index (k : ℕ) := {π : Equiv.Perm (Fin k) // Full π}

theorem peak (hk : 4 ≤ k) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ i : Index k, P k false u = dimH (lengths i.val false (pm u)) := by
  classical
  filter_upwards [eventually_all.mpr (dominates hk)] with u hu
  let f := fun π : Equiv.Perm (Fin k) ↦ dimH (lengths π false (pm u))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have h : P k false u = f i := by
    rw [P,dimension_eq]
    exact le_antisymm (iSup_le fun j ↦ hi j (Finset.mem_univ _)) (le_iSup f i)
  exact ⟨⟨i,hu i h.le⟩,h⟩

end Peak

end PMix.Fixed
