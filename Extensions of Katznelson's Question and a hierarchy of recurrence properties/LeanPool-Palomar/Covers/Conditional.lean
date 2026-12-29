module
public import Covers.Pulse
public import Covers.Contrast

/-! The local conditional update on the good tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

theorem update_profile {n t : ℕ} (ht : n ≤ t) {x : D.X} (hx : x ∈ calm D n) :
    profile t x = (profile (t+1) x).biased (Answer.question t) (coin (D.base x t 3)) := by
  unfold profile
  rw [D.update x t]
  exact blend_zero (D.ps t) (calm_iff.mp hx t ht) _

theorem fixed_calm (D : Device S) (n t : ℕ) (s : Torus) :
    changeAt D t 3 s ⁻¹' calm D n = calm D n := by
  ext x
  simp only [mem_preimage,calm_iff,changed_base,show (1:ℕ) ≠ 3 by decide,and_false,
    ite_false,zero_add]

theorem changed_profile {n t : ℕ} (ht : n ≤ t) (s : Torus) {x : D.X} (hx : x ∈ calm D n) :
    profile t (changeAt D t 3 s x) =
      (profile (t+1) x).biased (Answer.question t) (coin (s + D.base x t 3)) := by
  have hh : changeAt D t 3 s x ∈ calm D n := by
    rw [← mem_preimage, fixed_calm]
    exact hx
  rw [update_profile ht hh,changed_base,ite_eq_left ⟨rfl,rfl⟩]
  unfold profile
  rw [changed_late]

theorem change_home (D : Device S) (t j : ℕ) (s : Torus) :
    MeasurableEmbedding (changeAt D t j s) :=
  (D.L.turn _ _ (pulse_bound t j s)).home.measurableEmbedding

end Katznelson.Eleven.Tempo
end
