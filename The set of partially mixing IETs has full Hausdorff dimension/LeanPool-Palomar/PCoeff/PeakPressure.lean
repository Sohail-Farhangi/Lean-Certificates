module

public import PCoeff.Peak
public import PCoeff.PressOld

/-! # Pressure over the orders where the full dimension can be attained -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

namespace Peak
open scoped Classical

variable (S : Index k → Section k) (R : Index k → Orders k)

def pressureDim (u : ℝ) :=
  ⨆ i, ENNReal.ofReal (Section.rhs (k:=k) ((S i).p u))

theorem winner (hk : 4 ≤ k) (hr : ∀ i, i.val ∈ R i) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ i, P k false u = inClass (R i) false (pm u) := by
  filter_upwards [peak hk] with u hu
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,le_antisymm (hi.le.trans (order_le (hr i))) class_le⟩

theorem formula (hr : ∀ i, i.val ∈ R i) (hk : 4 ≤ k) (hh : ∀ i, (S i).Cover (R i))
    (hl : ∀ i, (S i).Insert Set.univ false) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε,
      D k false u = P k false u ∧ P k false u = pressureDim S u := by
  have he := eventually_all.mpr (fun i ↦
    ((S i).upper (R i) (by omega) (hh i)).and ((S i).lower _ (hl i)))
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and (winner R hk hr))
  refine ⟨ε,hε,fun u hv ↦ ?_⟩
  obtain ⟨hu,i,hi⟩ := hs hv
  have h₁ : P k false u ≤ pressureDim S u := by
    rw [hi]
    refine le_trans ?_ (le_iSup (fun i ↦ ENNReal.ofReal
      (Section.rhs (k:=k) ((S i).p u))) i)
    have hn := ne_top_of_le_ne_top (P_ne_top (by omega : 1 ≤ k))
      (show inClass (R i) false (pm u) ≤ P k false u from class_le)
    exact (ENNReal.ofReal_toReal hn).symm.le.trans (ENNReal.ofReal_le_ofReal (hu i).1)
  have h₂ : pressureDim S u ≤ D k false u := by
    apply iSup_le
    intro i
    have hi := (hu i).2
    rw [all_orders] at hi
    exact (ENNReal.ofReal_le_ofReal hi).trans ENNReal.ofReal_toReal_le
  exact ⟨le_antisymm (D_le_P _ _ _) (h₁.trans h₂),le_antisymm h₁ (h₂.trans (D_le_P _ _ _))⟩

end Peak

end PMix.Fixed
