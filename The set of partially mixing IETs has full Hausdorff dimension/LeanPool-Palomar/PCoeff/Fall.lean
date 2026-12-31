module

public import PCoeff.Combo

/-! # An arbitrarily small exceptional set of starting points -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


theorem fall {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {D : ℝ} (hD : 0 < D)
    (h : ∀ n, ∃ k, D ≤ f n - f k) : False := by
  have aux : ∀ m : ℕ, ∃ n, (m:ℝ)*D + f n ≤ f 0 := by
    intro m
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨k,hk⟩ := h n
      exact ⟨k,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (f 0/D)
  obtain ⟨n,hn⟩ := aux m
  linarith only [hn,hf n,(div_lt_iff₀ hD).mp hm]

variable {G : Gauge ι} {L : ℝ → Window ι X} {c : ℝ}

/-- It is enough to have the cylinder law for one of the symbol processes. -/
def Readable (W : Window ι X) : Prop :=
  ∀ n (l : ℤ) (E : Set (Word ι n)), MeasurableSet (block W n l ⁻¹' E)

theorem Volumes.find_prefix (V : Volumes μ G L) (D : Data G L) (u : ℝ)
    (M : Readable (L u)) (hc : c < G.rateCut)
    (η : ℝ) (hη : 0 < η) : ∃ n, G.mass (G.stall c n) G.b < η := by
  obtain ⟨ε,hε,h⟩ := G.breaker D hc
  by_contra! hn
  apply fall (f := fun n ↦ μ.real (stalls G (L u) c 0 n))
    (fun _ ↦ measureReal_nonneg) (div_pos (mul_pos hη hε) V.pos')
  intro n
  obtain ⟨m,F,hF,hb⟩ := h n
  refine ⟨n+m,(div_le_iff₀' V.pos').mpr ?_⟩
  exact (mul_le_mul (hn n) hF hε.le (G.mass_nn _ _)).trans
    (V.combo u (M _ _ _) hb)

end Rare
end PMix.Fixed
