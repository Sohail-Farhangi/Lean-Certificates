module

public import PCoeff.GateScreen

/-! # Absorption of constant factors by the remaining exponential margin -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


variable {σ : ℝ}

theorem margin (k : ℕ) (hb : 0 < B) (hs : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      4 * k * exp ((σ/4)*m) * exp ((σ/4)*m) < δ * (1/(2*B)) * exp (σ*m) := by
  have hu : Tendsto (fun m : ℕ ↦ exp (σ/2*m)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [hu.eventually (eventually_gt_atTop (4*k/(δ*(1/(2*B)))))] with m hm
  have he := (div_lt_iff₀ (by positivity : 0 < δ*(1/(2*B)))).mp hm
  have hh := mul_lt_mul_of_pos_right he (exp_pos (σ/2*m))
  rw [mul_assoc (4 * _),← exp_add,show σ/4*m+σ/4*m = σ/2*m by ring]
  apply hh.trans_eq
  rw [mul_comm (exp _) _,mul_assoc,← exp_add,show σ/2*m+σ/2*m = σ*m by ring]

end PMix.Window.Gate
