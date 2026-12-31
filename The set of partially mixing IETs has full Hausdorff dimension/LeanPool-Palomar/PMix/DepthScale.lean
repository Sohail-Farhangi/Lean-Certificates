module

public import PMix.DepthStep

/-! # Composing the history and controlling its scale -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def scale : ℕ → ℝ
  | 0 => 1
  | j+1 => z.step j * scale j

theorem down (i : ℕ) :
    Return (A.layout (z.state i)).board (A.layout (z.state 0)).board (z.scale i) := by
  induction i with
  | zero => exact Return.identity _
  | succ i ih => exact (z.returns A i).comp ih

include A in
theorem scale_bound (i : ℕ) : z.scale i ≤ ((2:ℝ)⁻¹)^i := by
  induction i with
  | zero => exact le_of_eq (pow_zero _).symm
  | succ i ih =>
    rw [scale,pow_succ']
    exact mul_le_mul (A.ratio (z.state (i+1))).2 ih (z.down A i).pos.le (by positivity)

include A in
theorem scale_limit : Tendsto z.scale atTop (𝓝 0) :=
  squeeze_zero (fun i ↦ (z.down A i).pos.le) (z.scale_bound A)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

def lower (i : ℕ) := Return.unwrap (z.C A i) (z.C A 0) (z.scale i)

theorem lower_succ (i : ℕ) (p : (z.C A 0).Points) :
    z.lower A (i+1) p = Return.unwrap (z.C A (i+1)) (z.C A i) (z.step i) (z.lower A i p) :=
  (Return.compose _ _ _ (z.returns A i) (z.down A i) p).symm

theorem lower_mp (i : ℕ) :
    MeasurePreserving (z.lower A i) (z.C A 0).area (z.C A i).area :=
  (z.down A i).preserve _ _

end Depth
end PMix.Reversal.Atlas
