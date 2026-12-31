module

public import PMix.SeenCompact
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-! # The past accumulation space of a two-sided tape -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Back

variable {X : Type*} [TopologicalSpace X] {z w : ℤ → X}

def move (k : ℤ) (z : ℤ → X) (i : ℤ) := z (i+k)
def past (z : ℤ → X) (j : ℕ) := move (-j) z

omit [TopologicalSpace X] in
theorem move_add (a b : ℤ) (z : ℤ → X) : move a (move b z) = move (a+b) z := by
  ext1 k
  simp only [move,add_assoc]

theorem continuous_move (k : ℤ) : Continuous (move k : (ℤ → X) → _) :=
  continuous_pi fun _ ↦ continuous_apply _

def shadow (z : ℤ → X) := {w | MapClusterPt w atTop (past z)}

theorem shadow_closed (z : ℤ → X) : IsClosed (shadow z) :=
  isClosed_setOfPred_clusterPt

variable [FirstCountableTopology X]

theorem stable (h : w ∈ shadow z) (k : ℤ) : move k w ∈ shadow z := by
  obtain ⟨a,ha,ht⟩ := (show MapClusterPt w atTop (past z) from h).tendsto_subseq
  let b (j : ℕ) := ((a j:ℤ)-k).toNat
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [ha.tendsto_atTop.eventually (eventually_ge_atTop (n+k.toNat))] with j hj
    unfold b
    omega
  have hm : Tendsto (past z ∘ b) atTop (𝓝 (move k w)) := by
    refine ((continuous_move k).continuousAt.tendsto.comp ht).congr' ?_
    filter_upwards [ha.tendsto_atTop.eventually (eventually_ge_atTop k.toNat)] with j hj
    simp only [Function.comp_apply,past,move_add]
    congr 1
    unfold b
    omega
  exact MapClusterPt.of_comp hb hm.mapClusterPt

end PMix.Back
