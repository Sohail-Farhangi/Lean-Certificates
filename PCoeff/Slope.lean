module

public import PCoeff.Growth

/-! # A quantitative slope inherited from each finite sum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open Real

variable {L H : ℝ → ℕ → ℝ} {C a b z : ℝ}

/-- Brackets over a fixed exponent interval. No smoothness or simple
eigenvalue of a transfer operator is needed. -/
structure Strip (L H : ℝ → ℕ → ℝ) (C a b z : ℝ) : Prop where
  estimate : ∀ p ∈ Icc a b, Bracket (L p) (H p) C
  lo : ∀ n, ContinuousOn (fun p ↦ L p n) (Icc a b)
  hi : ∀ n, ContinuousOn (fun p ↦ H p n) (Icc a b)
  tilt : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → ∀ n,
    L q n ≤ L p n * exp (-(n:ℝ)*(z*(q-p)))
  pos : 0 < z

def pressure (L : ℝ → ℕ → ℝ) (p : ℝ) := value (L p)

variable {p q : ℝ} (h : Strip L H C a b z)
include h

theorem Strip.slope (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hle : p ≤ q) :
    pressure L q ≤ pressure L p - z * (q-p) := by
  apply le_of_tendsto_of_tendsto (((h.estimate _ hq).growth).1)
    ((((h.estimate _ hp).growth).1).sub_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi := Real.log_le_log ((h.estimate _ hq).pos n) (h.tilt p hp q hq hle n)
  rw [log_mul ((h.estimate _ hp).pos _).ne' (exp_pos _).ne',log_exp,neg_mul,
    ← sub_eq_add_neg] at hi
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change log (L q n)/n ≤ log (L p n)/n - z*(q-p)
  rw [le_sub_iff_add_le,le_div_iff₀ h0,add_mul,div_mul_cancel₀ _ h0.ne']
  linarith

end Pressure
end PMix.Fixed
