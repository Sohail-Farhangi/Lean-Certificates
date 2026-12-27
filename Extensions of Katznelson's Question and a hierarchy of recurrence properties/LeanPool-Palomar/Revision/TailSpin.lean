module
public import Revision.PowerMap
public import Revision.Speeds

/-! Small change of the auxiliary factor under every prescribed shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem slow_factor {a : Spin → Spin} (ha : Continuous a) {ε : ℝ} (he : 0 < ε)
    {B : ℕ} (hB : 0 < B) (q : ℕ) :
    ∃ N : ℕ, q < N ∧ B ∣ N ∧ ∀ p : ℕ, ∀ d < p, ∀ z,
        dist (a (rot (d • root (p*N))*z)) (a z) < ε := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ha) ε he
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous rot_cont) δ hd
  obtain ⟨k,hk⟩ := exists_nat_gt (max (q:ℝ) (1/η))
  obtain ⟨hk₀,hk₁⟩ := max_lt_iff.mp hk
  have hq : q < k := by exact_mod_cast hk₀
  have hu : k ≤ k*B := Nat.le_mul_of_pos_right k hB
  have hp : 0 < k*B := by omega
  refine ⟨k*B,by omega,dvd_mul_left _ _,fun p d hd z => h ?_⟩
  have hr : ‖d • root (p*(k*B))‖ < η := by
    refine (short_bound hp (⟨d,hd⟩ : Fin p)).trans ?_
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hη).mp (hk₁.trans_le (by exact_mod_cast hu))
  have hs := hh (a := d • root (p*(k*B))) (b := 0) (by rwa [dist_zero_right])
  rw [rot_zero] at hs
  simpa only [FiniteRotation.spin_right,one_mul] using
    (show dist (rot (d • root (p*(k*B)))*z) (1*z) < δ by
      rw [FiniteRotation.spin_right]; exact hs)

end Katznelson.Sampler
end
