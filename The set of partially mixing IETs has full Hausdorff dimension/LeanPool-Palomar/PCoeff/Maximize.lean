module

public import PCoeff.Partition
public import PCoeff.ClassFormula

/-! # Maximizing the pressure identity over contributing classes -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Partition
variable (A : Partition k) (S : A.index → Section k)


def pressureDim (u : ℝ) : ℝ≥0∞ :=
  ⨆ i, ENNReal.ofReal (Section.rhs (k:=k) ((S i).p u))

theorem fixed (hk : 4 ≤ k) (hh : ∀ i, (S i).Cover (A.cls i))
    (hl : ∀ i, (S i).Insert (A.cls i) false) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      D k false u = P k false u ∧ P k false u = A.pressureDim S u := by
  have he := eventually_all.mpr
    (fun i ↦ (S i).class_formula (A.cls i) (by omega) (hh i) (hl i))
  filter_upwards [he,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with u hu hu' hu''
  have hm : ∀ T, pm u T → hasPM T := fun _ h ↦ ⟨u,hu',hu'',h⟩
  unfold D P pressureDim
  rw [A.formula (F:=both u) (fun _ h ↦ hm _ h.1),A.formula hm]
  constructor
  · exact iSup_congr fun i ↦ (hu i).1
  apply iSup_congr
  intro i
  rw [← (hu i).2, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (P_ne_top (by omega : 1 ≤ k)) class_le

theorem neighborhood (hk : 4 ≤ k) (hh : ∀ i, (S i).Cover (A.cls i))
    (hl : ∀ i, (S i).Insert (A.cls i) false) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε,
      D k false u = P k false u ∧ P k false u = A.pressureDim S u := by
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (A.fixed S hk hh hl)
  exact ⟨ε,hε,fun _ h ↦ hs h⟩

end Partition
end PMix.Fixed
