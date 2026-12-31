module

public import PCoeff.Bracket

/-! # Distortion and boundary costs produce a pressure bracket -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


variable {A B f : ℕ → ℝ} {K : ℝ}

theorem Boundary.bracket (h : Boundary A B f) (hk : 1 ≤ K)
    (ha : ∀ m n, A (m+n) ≤ K * A m * A n) :
    Bracket B (fun n ↦ K*A n) (2*K) := by
  have hp := zero_le_one.trans hk
  refine ⟨h.pos,h.append,?_,?_,?_⟩
  · intro m n
    exact (mul_le_mul_of_nonneg_left (ha m n) hp).trans_eq (by ring)
  · intro n
    exact (h.safe n).trans (le_mul_of_one_le_left ((h.pos _).le.trans (h.safe n)) hk)
  intro n
  exact (mul_le_mul_of_nonneg_left (h.squeeze n) hp).trans_eq (by ring)

end Pressure
end PMix.Fixed
