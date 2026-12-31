module

public import PCoeff.WordSum

/-! # Continuity of restricted word sums and the one-sided tilt -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


variable (E : Set (Word ι n))

theorem mass_cont : ContinuousOn (G.mass E) (Icc G.a G.b) := by
  apply continuousOn_tsum (f := fun w p ↦ G.term E p w) _
    (G.all_summable (left_mem_Icc.mpr G.ab.le) n)
  · intro w p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (G.term_nn _ _ _)]
    exact (G.term_le E _ w).trans (G.mono_wt hp.1 w)
  intro w
  by_cases hw : w ∈ E
  · simp only [term,indicator_of_mem hw,wt]
    fun_prop
  simp only [term,indicator_of_notMem hw]
  exact continuousOn_const

theorem mass_tilt (hp : p ∈ Icc G.a G.b) (hq : q ∈ Icc G.a G.b) (hle : p ≤ q) :
    G.mass E q ≤ G.mass E p * exp (-(n:ℝ)*(G.z*(q-p))) := by
  unfold mass
  rw [← tsum_mul_right]
  apply (G.sums hq E).tsum_le_tsum _ ((G.sums hp E).mul_right _)
  intro w
  by_cases hw : w ∈ E
  · simp only [term,indicator_of_mem hw,wt,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (G.large n w) (sub_nonneg.mpr hle)]
  simp [term,hw]

end Gauge
end Pressure
end PMix.Fixed
