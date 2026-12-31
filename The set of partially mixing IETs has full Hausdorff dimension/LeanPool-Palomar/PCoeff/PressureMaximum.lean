module

public import PCoeff.TrapReach

/-! # Uniqueness of the pressure zeros and attainment of the maximum -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open Peak Pressure PMix.Lineage
open scoped Classical
variable {n k : ℕ}


/-- The finite family of section dimensions is indexed by full-dimensional
candidate orders. Each candidate is assigned its marked Rauzy return section.
Repetitions in this presentation do not affect the maximum. -/
def values (hk : 4 ≤ n+2) (u : ℝ) (i : Index (n+2)) :=
  ENNReal.ofReal (Section.rhs (k:=n+2) ((lighted hk i).p u))

def pressureZeros (hk : 4 ≤ n+2) (u : ℝ) :=
  ∀ i, ∀ p, IsRoot (lighted hk i).gauge (lighted hk i).tests u p ↔ p = (lighted hk i).p u

theorem unique_small (hk : 4 ≤ n+2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), pressureZeros hk u := by
  unfold pressureZeros
  refine eventually_all.mpr fun i ↦ ?_
  filter_upwards [(lighted hk i).data.exists_unique,(lighted hk i).data.root_spec]
    with u hu he p
  exact ⟨fun h ↦ hu.unique h he,fun h ↦ h.symm ▸ he⟩

theorem attained (hk : 4 ≤ n+2) (u : ℝ) :
    IsGreatest (range (values hk u)) (Peak.pressureDim (lighted hk) u) := by
  obtain ⟨_,i,_⟩ := (peak hk).exists
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (values hk u)
    ⟨i,Finset.mem_univ _⟩
  change IsGreatest _ (⨆ i, values hk u i)
  refine ⟨⟨j,le_antisymm (le_iSup _ _) (iSup_le fun a ↦ hj _ (Finset.mem_univ a))⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  exact le_iSup _ _

end PMix.Fixed
