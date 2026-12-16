module
public import Katznelson.GateLevels

/-! Uniform propagation through every earlier history. The tolerance never depends on the terminal rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

theorem control (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : ℕ → Gate) (h : ℕ → Spin) (v v' : Spin),
      dist v v' < δ → dist (walk n g h v) (walk n g h v') < ε := by
  induction n generalizing ε with
  | zero => exact ⟨ε,he,fun _ _ _ _ u => u⟩
  | succ n ih =>
    obtain ⟨ρ,hρ,hc⟩ := ih ε he
    obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (transform_cont n)) ρ hρ
    refine ⟨δ,hd,fun g h v v' hv => ?_⟩
    rw [walk,walk]
    apply hc
    rw [spin_right]
    apply hu (a := (g n,v)) (b := (g n,v'))
    simpa [Prod.dist_eq] using hv

def Close (δ : ℝ) (p q : Gate) : Prop :=
  dist p q < δ ∨ (p.1 = shut ∧ q.1 = shut)

def Budget (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ g h v (p q : Gate), Close δ p q →
  dist (walk n g h (transform n p v * h n))
    (walk n g h (transform n q v * h n)) ≤ ε

theorem allowance (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Budget n ε δ := by
  obtain ⟨ρ,hρ,hc⟩ := control n ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (transform_cont n)) ρ hρ
  refine ⟨δ,hd,fun g h v p q hp => (hc g h _ _ ?_).le⟩
  rw [spin_right]
  rcases hp with h | ⟨h₁,h₂⟩
  · apply hu (a := (p,v)) (b := (q,v))
    simpa [Prod.dist_eq] using h
  unfold transform
  rw [h₁,h₂,gate_shut p.2 q.2,dist_self]
  exact hρ

end Katznelson.Palette
end
