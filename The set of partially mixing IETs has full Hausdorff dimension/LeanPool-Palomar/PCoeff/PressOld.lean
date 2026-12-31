module

public import PCoeff.Minimum

/-! # The maximal pressure when the lower models use a changed starting order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

namespace Partition
variable (A : Partition k) (S : A.index → Section k)

theorem any_order (hk : 4 ≤ k) (hh : ∀ i, (S i).Cover (A.cls i))
    (hl : ∀ i, (S i).Insert Set.univ false) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε,
      D k false u = P k false u ∧ P k false u = A.pressureDim S u := by
  have he := eventually_all.mpr (fun i ↦
    ((S i).upper (A.cls i) (by omega) (hh i)).and ((S i).lower _ (hl i)))
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and unit_small)
  refine ⟨ε,hε,fun u hv ↦ ?_⟩
  obtain ⟨hu,hα,hα'⟩ := hs hv
  have hm : ∀ T, pm u T → hasPM T := fun _ h ↦ ⟨u,hα,hα',h⟩
  have h₁ : P k false u ≤ A.pressureDim S u := by
    rw [P,A.formula hm]
    refine iSup_mono fun i ↦ ?_
    have hn := ne_top_of_le_ne_top (P_ne_top (by omega : 1 ≤ k))
      (show inClass (A.cls i) false (pm u) ≤ P k false u from class_le)
    exact (ENNReal.ofReal_toReal hn).symm.le.trans (ENNReal.ofReal_le_ofReal (hu i).1)
  have h₂ : A.pressureDim S u ≤ D k false u := by
    apply iSup_le
    intro i
    have hi := (hu i).2
    rw [all_orders] at hi
    exact (ENNReal.ofReal_le_ofReal hi).trans ENNReal.ofReal_toReal_le
  exact ⟨le_antisymm (D_le_P _ _ _) (h₁.trans h₂),le_antisymm h₁ (h₂.trans (D_le_P _ _ _))⟩

end Partition

end PMix.Fixed
