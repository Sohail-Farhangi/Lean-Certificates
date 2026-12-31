module

public import PCoeff.GateMargin

/-! # Recovering the strict slab gap from the local frequency scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {σ r s : ℝ} {L : ℕ}

theorem absorb (k : ℕ) (hb : 0 < B) (hs : 0 < σ) (hd : 0 < δ)
    (hl : ∀ m : ℕ, (B^(m/L))^2 ≤ exp ((σ/4)*m)) :
    ∀ᶠ m : ℕ in atTop, ∀ r s : ℝ, 0 ≤ r → 1/(2*B) ≤ r * exp (σ/4*m) →
      exp (σ*m) ≤ s → 4 * k * (B^(m/L))^2 < δ*r*s := by
  filter_upwards [margin k hb hs hd] with m hm r s hr he hu
  apply lt_of_mul_lt_mul_right _ (exp_pos (σ/4*m)).le
  calc
    _ ≤ 4 * k * exp (σ/4*m) * exp (σ/4*m) := by
      gcongr; exact hl m
    _ < _ := hm
    _ ≤ δ * (r * exp (σ/4*m)) * s := by gcongr
    _ = _ := by ring

end PMix.Window.Gate
