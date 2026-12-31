module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniformity of drift over the starting state (§5)
The initial state can change with n. The proof compactifies the expected
occupation measures, not the random trajectories. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace PMix.Window

variable {X Y I : Type*} [TopologicalSpace Y] [CompactSpace Y] [FirstCountableTopology Y]

theorem uniform_of_stationary (occ : ℕ → X → Y)
    (g : Y → ℝ) (hg : Continuous g) (d : I → Y → ℝ) (hd : ∀ i, Continuous (d i))
    (hb : ∀ i, ∃ B : ℝ, ∀ n > 0, ∀ x, |d i (occ n x)| ≤ B / n)
    {a : ℝ} (ha : 0 < a) (hs : ∀ y, (∀ i, d i y = 0) → a ≤ g y) :
    ∀ᶠ n in atTop, ∀ x, a/2 ≤ g (occ n x) := by
  by_contra h
  have h' : ∃ᶠ n in atTop, ∃ x, g (occ n x) < a/2 := by
    simpa [not_forall, not_le] using not_eventually.mp h
  obtain ⟨φ,hφ,hx⟩ := extraction_of_frequently_atTop h'
  choose x hx using hx
  obtain ⟨y,ψ,hψ,hy⟩ := CompactSpace.tendsto_subseq (fun n ↦ occ (φ n) (x n))
  have hg' : g y ≤ a/2 := le_of_tendsto (hg.continuousAt.tendsto.comp hy)
    (.of_forall fun n ↦ (hx (ψ n)).le)
  apply (show a/2 < a by linarith).not_ge
  refine le_trans (hs y ?_) hg'
  intro i
  obtain ⟨B,hB⟩ := hb i
  have hp := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have htop := (tendsto_const_div_atTop_nhds_zero_nat B).comp hp
  have hzero : |d i y| ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((hd i).continuousAt.tendsto.comp hy).abs htop
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
    exact hB _ hn _
  exact abs_nonpos_iff.mp hzero


/-- Law j is the state distribution after j steps. Occ n represents the
mean of the first n laws. The state transition is tested against continuous
observables, so the telescoping identity is uniform in the starting point. -/
theorem drift_of_occupation (T : I → I) (E : I → Y → ℝ) (hE : ∀ f, Continuous (E f))
    (law occ : ℕ → X → Y)
    (step : ∀ f j x, E (T f) (law j x) = E f (law (j+1) x))
    (avg : ∀ f n, 0 < n → ∀ x, E f (occ n x) = (∑ j ∈ Finset.range n, E f (law j x)) / n)
    (g : I) {a : ℝ} (ha : 0 < a)
    (hs : ∀ y, (∀ i, E (T i) y = E i y) → a ≤ E g y) :
    ∀ᶠ n : ℕ in atTop, ∀ x, (n : ℝ)*a/2 ≤ ∑ j ∈ Finset.range n, E g (law j x) := by
  let d := fun i y ↦ E (T i) y - E i y
  have hb (i : I) : ∃ B : ℝ, ∀ n > 0, ∀ x, |d i (occ n x)| ≤ B / n := by
    obtain ⟨C,hC⟩ := (isCompact_range (hE i).abs).bddAbove
    refine ⟨C+C,fun n hn x ↦ ?_⟩
    unfold d
    rw [avg _ _ hn,avg _ _ hn,← sub_div,← Finset.sum_sub_distrib]
    simp only [step,abs_div, Nat.abs_cast]
    rw [Finset.sum_range_sub (fun j ↦ E i (law j x))]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (hC ⟨_,rfl⟩) (hC ⟨_,rfl⟩))) (Nat.cast_nonneg _)
  have hu := uniform_of_stationary occ (E g) (hE g) d
    (fun i ↦ (hE _).sub (hE _)) hb ha (fun y hy ↦ hs y (fun i ↦ sub_eq_zero.mp (hy i)))
  filter_upwards [hu,eventually_gt_atTop 0] with n h hn x
  have hx := h x
  rw [avg g n hn x,le_div_iff₀ (by positivity : 0 < (n:ℝ))] at hx
  linarith

end PMix.Window
