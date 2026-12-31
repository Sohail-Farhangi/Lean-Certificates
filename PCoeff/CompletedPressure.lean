module

public import PCoeff.CompletedLevels
public import PCoeff.Excision

/-! # The attained pressure formula in real dimension coordinates -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lebesgue

open PMix.Fixed PMix.Lineage
open scoped Classical

/-- For the standard indexing k = n+2 the supremum over the pressure
dimensions is a maximum. Both the dimension and the candidate values in
this statement are real numbers (there is no positive-part truncation). -/
theorem theoremB_pressure_completed (n : ℕ) (hk : 4 ≤ n+2) :
    (∀ i, Tendsto (lighted hk i).p (𝓝[>] 0) (𝓝 ((n+2:ℕ):ℝ))) ∧
    ∃ α₀ ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioo 0 α₀,
      Ddim (n+2) false u = Pdim (n+2) false u ∧ pressureZeros hk u ∧
      IsGreatest (range (fun i ↦ (↑(n+1 : ℕ) : ℝ) -
        (((n+2:ℕ):ℝ) - (lighted hk i).p u) / 2)) (Pdim (n+2) false u).toReal := by
  obtain ⟨ht,ε,hε,h⟩ := theoremB n hk
  refine ⟨ht,min ε 1,⟨lt_min hε one_pos,min_le_right ..⟩,fun u hu ↦ ?_⟩
  obtain ⟨he,_,⟨⟨i,hi⟩,hm⟩,hz⟩ := h u ⟨hu.1,hu.2.trans_le (min_le_left ..)⟩
  rw [Pdim_eq,Ddim_eq]
  have hval (j) : (values hk u j).toReal =
      (↑(n+1 : ℕ) : ℝ) - (((n+2:ℕ):ℝ) - (lighted hk j).p u) / 2 := by
    have hroot := (hz j _).mpr rfl
    exact ENNReal.toReal_ofReal (Section.rhs_nn (show 2 ≤ n+2 by omega)
      ((lighted hk j).gauge.apos.trans hroot.1.1))
  refine ⟨he,hz,⟨i,by rw [← hi]; exact (hval i).symm⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact (hval j).symm.le.trans (ENNReal.toReal_mono (P_ne_top (by omega))
    (hm (mem_range_self j)))

end PMix.Lebesgue
