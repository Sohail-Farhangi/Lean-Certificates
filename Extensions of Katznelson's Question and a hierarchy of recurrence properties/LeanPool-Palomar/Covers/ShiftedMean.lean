module
public import Covers.CutOrbit
public import Covers.BadSet

/-! Finite averages of the observed test keep its integral under any invariant law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Refreshing Belief

set_option synthInstance.maxSize 1024
variable {S : Set Profile} (D : Device S)

variable (t : ℕ) (s : Grid) (f : C(Ambient S,ℝ))

def trials (i : s.I) (x : D.X) := f (D.change t (s.q i) x).val
def sampled (x : D.X) := avg fun i => D.trials t s f i x

theorem sampled_bound (x : D.X) : |D.sampled t s f x| ≤ ‖f‖ :=
  avg_bounded fun _ => (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)

variable {B : Tempo D} {μ : ProbabilityMeasure D.X}

theorem trials_int (h : B.flow.InvariantLaw μ) (i : s.I) :
    Integrable (D.trials t s f i) (μ:Measure D.X) :=
  (D.change_keeps h t (s.q i)).integrable_comp_of_integrable (g:=fun x : D.X => f x.val)
    (intg (X:=D.L.Space) (f:=fun x => f x.val) (f.continuous.comp continuous_subtype_val))

theorem sampled_int (h : B.flow.InvariantLaw μ) :
    Integrable (D.sampled t s f) (μ:Measure D.X) :=
  avg_integrable (D.trials_int t s f h)

theorem sampled_eq (h : B.flow.InvariantLaw μ) :
    (∫ x, D.sampled t s f x ∂(μ:Measure D.X)) = ∫ x, f x.val ∂(μ:Measure D.X) := by
  have he (i : s.I) :
      (∫ x, D.trials t s f i x ∂(μ:Measure D.X)) = ∫ x, f x.val ∂(μ:Measure D.X) :=
    (D.change_keeps h t (s.q i)).integral_comp (D.change_embedding _ _) (fun x => f x.val)
  unfold sampled
  rw [avg_integral (D.trials_int t s f h)]
  simp only [he,avg_const]

end Katznelson.Eleven.Device
end
