module
public import Covers.Cap

/-! Uniform transfer of the two input errors, independent of the address spaces. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

def Capped (v : Duo) := ∀ b, ‖v b‖ ≤ 1

def Price (m : Order) (δ ε : ℝ) :=
  ∀ (v w : Duo), Capped v → Capped w → (∀ b, dist (v b) (w b) ≤ 5*δ) →
    dist (fuse m v) (fuse m w) < ε

theorem price (m : Order) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ δ ≤ r, Price m δ ε := by
  let C := Metric.closedBall (0:Duo) 1
  have hc : IsCompact C := isCompact_closedBall _ _
  have hm {v : Duo} (h : Capped v) : v ∈ C := by
    unfold C
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact h
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (fuse_cont m).continuousOn) ε he
  refine ⟨r/6,by positivity,fun δ hd v w hv hw hg => h _ (hm hv) _ (hm hw) ?_⟩
  rw [dist_pi_lt_iff hr]
  exact fun b => (hg b).trans_lt (by linarith)

end Katznelson.Iris
end
