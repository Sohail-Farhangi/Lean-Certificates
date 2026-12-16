module
public import Katznelson.Transport

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open NilBohr.Malcev
open Metric

abbrev Code := {p : Σ n : ℕ, Σ k : ℕ, View.Data n k //
  ∃ V : View p.1, V.Fits p.2.2}

namespace Code
variable (c : Code)

def sample := c.property.choose

theorem fits : c.sample.Fits c.val.2.2 := c.property.choose_spec

def test (q R j : ℕ) : Test := by
  let V := c.sample
  let K := closedBall (0 : Vec c.val.1) (R:ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Nonempty K := ⟨⟨0,mem_closedBall_self (Nat.cast_nonneg R)⟩⟩
  let : IsTopologicalGroup V.M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, V.M.E) ∞
  exact {
    M := V.M
    q := q+1
    pos := q.succ_pos
    K := K
    a := fun x => V.D.p (V.C.e.symm x.val) * V.D.b
    cont := (V.D.localMap.continuous.comp
      (V.C.e.symm.continuous.comp continuous_subtype_val)).mul continuous_const
    η := 1/((j:ℝ)+1)
    radius := by positivity }

end Code

end Katznelson.Flag
end
