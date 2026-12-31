module

public import PCoeff.Pressure
public import PCoeff.WindowTest
public import PCoeff.BlockFloor

/-! # Finitely many safe words control arbitrary lengths -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} (G : Gauge ι) (W : ℝ → Window ι X) {c r p : ℝ}


theorem finite_witness {n : ℕ} (hp : p ∈ Icc G.a G.b) {E : Set (Word ι n)}
    (h : c < G.mass E p) :
    ∃ s : Finset (Word ι n), ↑s ⊆ E ∧ c < ∑ w ∈ s, G.wt p w := by
  classical
  obtain ⟨s,hs⟩ := ((G.sums hp E).hasSum.eventually (lt_mem_nhds h)).exists
  refine ⟨s.filter (· ∈ E),fun w hw ↦ (Finset.mem_filter.mp hw).2,?_⟩
  rw [Finset.sum_filter]
  simpa only [Gauge.term,Set.indicator] using hs

theorem safe_for_small (hf : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n)
    {n : ℕ} (h : c < G.mass (Set.univ : Set (Word ι n)) G.b) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), c ≤ G.Z (W u).safe G.b n := by
  obtain ⟨s,_,hs⟩ := finite_witness G (right_mem_Icc.mpr G.ab.le) h
  have ht : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ w ∈ s, w ∈ (W u).safe n :=
    (eventually_all_finset s).mpr fun w _ ↦ hf n w
  filter_upwards [ht] with u hu
  have he := (G.sums (right_mem_Icc.mpr G.ab.le) ((W u).safe n)).sum_le_tsum s
    (fun _ _ ↦ G.term_nn _ _ _)
  exact hs.le.trans ((Finset.sum_congr rfl fun w hw ↦
    (Set.indicator_of_mem (hu w hw) (G.wt G.b)).symm).le.trans he)

end Pressure
end PMix.Fixed
