module
public import Covers.Risk
public import Covers.MeanGap

/-! Integration over the whole good tail; no conditioning by a possibly zero probability. -/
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

abbrev limited (μ : ProbabilityMeasure D.X) (n : ℕ) :=
  (μ:Measure D.X).restrict (calm D n)

theorem limited_preserves (h : B.flow.InvariantLaw μ) (n t : ℕ) (s : Torus) :
    MeasurePreserving (changeAt D t 3 s) (limited μ n) (limited μ n) := by
  have he := (change_preserves h t 3 s).restrict_preimage
    (calm_closed (D:=D) n).measurableSet
  rwa [fixed_calm] at he

theorem limited_mass (μ : ProbabilityMeasure D.X) (n : ℕ) :
    (limited μ n).real univ ≤ 1 := by
  rw [limited,measureReal_def,Measure.restrict_apply_univ]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact prob_le_one)

def mean (μ : ProbabilityMeasure D.X) (n k t : ℕ) :=
  ∫ x, risk k t x ∂(limited μ n)

theorem mean_inc (h : B.flow.InvariantLaw μ) (k : ℕ) {n t : ℕ} (ht : n ≤ t) :
    (∫ x, corr k t x ^ 2 ∂(limited μ n)) = 2*(mean μ n k (t+1) - mean μ n k t) := by
  apply mean_gap (risk_cont k t) (risk_cont k (t+1)) (corr_cont k t)
    (limited_preserves h n t (root 2)) (limited_preserves h n t (root 4))
    (limited_preserves h n t (root 2+root 4))
    (change_home ..) (change_home ..) (change_home ..)
  exact (ae_restrict_mem (calm_closed n).measurableSet).mono fun _ hx => point_mean ht hx k

end Katznelson.Eleven.Tempo
end
