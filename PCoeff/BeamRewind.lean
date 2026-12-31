module

public import PCoeff.BeamBand

/-! # Backward vertical propagation from a horizontal line of successes -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Beam
variable {W : Axes μ} {a b d h g : ℝ} {m n : ℕ} {p : X}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem rewind (q : X) (hq : W.V.move (m*h) p = q)
    (he : ∀ j : ℕ, j ≤ m → W.H.move (j*(-g)) q ∉ miss W g h) :
    p = W.H.move (m*(-g)) q := by
  induction m generalizing p with
  | zero => simpa only [Nat.cast_zero,zero_mul,W.V.zero,W.H.zero] using hq
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,W.V.add] at hq
    have hh := ih hq (fun j hj ↦ he j (by omega))
    have hv : W.H.move g (W.H.move (((m+1:ℕ):ℝ)*(-g)) q) =
        W.V.move h (W.H.move (((m+1:ℕ):ℝ)*(-g)) q) := not_not.mp (he _ le_rfl)
    apply (W.V.move h).injective
    rw [hh,← hv,← W.H.add,Nat.cast_succ,add_mul,one_mul,add_assoc,neg_add_cancel,add_zero]

end Beam
end Defect
end PMix.Fixed
