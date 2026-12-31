module

public import PMix.StampTrial

/-! # Bounds for the elementary floor contrast -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}


theorem trial_bound (E : Set ℝ) (p : ℕ) (J : Fin (n+2)) (a s : ℕ)
    (I K : Fin (n+2)) (d : ℤ) (r : ℕ) :
    |P.trial E p J a s I K d r| ≤ 1 := by
  unfold trial contrast bit
  split_ifs <;> norm_num

end PMix.Reversal.Chain
