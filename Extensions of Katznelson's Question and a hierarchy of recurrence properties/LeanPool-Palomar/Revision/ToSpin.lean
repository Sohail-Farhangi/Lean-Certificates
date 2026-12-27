module
public import Revision.Scaling
public import Revision.Narrow

/-! A short interval of central characters suffices to simulate any scalar rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open scoped Quaternion
open Spin

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {M d : ℕ} {c : G} {k : ℤ} {F : Fin d → G → ℂ}

theorem toSpin (h : Nonvanishing F) (hf : Wave M c k F) (hc : c^M = 1)
    (hd : d ≤ M) (hp : 0 < M) (hF : ∀ i, Continuous (F i))
    (θ : ℝ) {η : ℝ} (he : 0 < η) (hl : loss d M k (θ:Torus) < (η/16)^2) :
    ∃ w : G → Spin, Continuous w ∧ ∀ x, dist (w (c*x)) (rot (θ:Torus)*w x) < η := by
  let u := signal F
  let W := pair c u M θ
  have hu : Continuous u := signal_cont h hF
  have hW : Continuous W := joinQ_cont hu (spare_cont hu c M θ)
  have hb (x : G) : 1/4 ≤ ‖W x‖ := pair_bound c u M θ x
  have hpos (x : G) : 0 < ‖W x‖ := lt_of_lt_of_le (by norm_num) (hb x)
  let w (x : G) := unit (W x) (hpos x)
  refine ⟨w, ((hW.norm.inv₀ (fun x => (hpos x).ne')).smul hW).subtype_mk _, fun x => ?_⟩
  have h₀ : ‖W x‖ • (rot (θ:Torus) * w x).val = (rot (θ:Torus)).val * W x := by
    rw [Metric.unitSphere.coe_mul,← mul_smul_comm,restore]
  apply (unit_dist (W (c*x)) (hb _) (rot (θ:Torus)*w x) ‖W x‖ (norm_nonneg _)).trans_lt
  rw [h₀]
  have hh := pair_move (u:=u) θ x (signal_peaks h hf hc hd hp x)
  have hs := signal_move h hf x (θ:Torus) (show 0 < η/16 by positivity) hl
  dsimp only [W,u] at *
  linarith

end Katznelson.CentralShift
end
