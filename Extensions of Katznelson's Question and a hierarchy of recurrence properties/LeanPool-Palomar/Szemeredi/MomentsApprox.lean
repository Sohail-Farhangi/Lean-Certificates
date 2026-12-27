module

public import Szemeredi.MomentsSection

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

/-! ## Closure properties of graph approximations -/

namespace Graph

theorem approx_term {e : H ν} {B : ℝ} (he : Bdd B e) (t : Test S μ) (ht : t ∈ G.tests) :
    G.OutputApprox (weight t.obsBound (pull hy e)) := by
  intro ε hε
  refine ⟨1, max B t.bound, fun _ => e, fun _ => t, fun _ => he.weaken (le_max_left _ _),
    fun _ => ht, fun _ => le_max_right _ _, ?_⟩
  simpa using hε

theorem approx_add {a b : H μ} (ha : G.OutputApprox a) (hb : G.OutputApprox b) :
    G.OutputApprox (a + b) := by
  intro ε hε
  obtain ⟨n, A, e, t, he, ht, hA, h₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨k, B, f, u, hf, hu, hB, h₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨n + k, max A B, Fin.append e f, Fin.append t u, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (he j).weaken (le_max_left _ _)
    · intro j
      rw [Fin.append_right]
      exact (hf j).weaken (le_max_right _ _)
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact ht j
    · intro j
      rw [Fin.append_right]
      exact hu j
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (hA j).trans (le_max_left _ _)
    · intro j
      rw [Fin.append_right]
      exact (hB j).trans (le_max_right _ _)
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem approx_smul (c : ℝ) {a : H μ} (ha : G.OutputApprox a) :
    G.OutputApprox (c • a) := by
  intro ε hε
  obtain ⟨n, B, e, t, he, ht, hB, herr⟩ := ha (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨n, max (‖c‖ * B) B, fun i => c • e i, t, ?_, ht, fun i =>
    (hB i).trans (le_max_right _ _), ?_⟩
  · intro i
    filter_upwards [Lp.coeFn_smul c (e i), he i] with z hz he'
    rw [hz, Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left he' (norm_nonneg _)).trans (le_max_left _ _)
  · simp only [map_smul, ← Finset.smul_sum, ← smul_sub, norm_smul]
    have h := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp herr
    exact lt_of_le_of_lt (by
      rw [mul_comm _ (‖c‖ + 1), add_mul]
      exact le_add_of_nonneg_right (by positivity) : _ ≤
        ‖a - ∑ i, weight (t i).obsBound (pull hy (e i))‖ * (‖c‖ + 1)) h

theorem approx_closed : IsClosed {a : H μ | G.OutputApprox a} := by
  apply isClosed_of_closure_subset
  intro a h ε hε
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp h (ε / 2) (half_pos hε)
  obtain ⟨n, B, e, t, he, ht, hB, herr⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨n, B, e, t, he, ht, hB, ?_⟩
  rw [dist_eq_norm] at hab
  exact (norm_sub_le_norm_sub_add_norm_sub _ b _).trans_lt
    ((add_lt_add hab herr).trans_eq (add_halves ε))

end Graph
end Szemeredi.Moments
