module

public import PCoeff.IncidenceShrink
public import PCoeff.IncidenceMass

/-! # Scale-uniform comparison on arbitrary submeasures -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


structure Scale (D ε R : ℝ) : Prop where
  bound : 0 ≤ D
  defect : 0 ≤ ε
  small : 24*ε ≤ 1
  radius : 0 ≤ R

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Scale.step (h : Scale D ε R) (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R)
    (hb : Active B X M) (n : ℕ) :
    |mass μ ν B (width n) - mass μ ν B (width (n+1))| ≤ modulus k D R M * shrink^n := by
  have ha : shrink^n ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos shrink_pos _,pow_le_one₀ shrink_pos.le shrink_lt.le⟩
  rw [width_succ,mass_step _ (width_pos _)]
  refine abs_integral_le_integral_abs.trans ?_
  exact signal_bound (hx.grow.at_power h.bound ha (by norm_num; linarith [h.defect,h.small]))
    (hy.grow.at_power h.bound ha (by norm_num; exact h.small)) ha h.bound h.radius
    hb hx.mass hy.mass hx.support hx.bound hy.bounded

def tailCost (k : ℕ) (D R M : ℝ) := modulus k D R M / (1-shrink)

theorem Scale.cost_nn (h : Scale D ε R) (k : ℕ) (hM : 0 ≤ M) :
    0 ≤ tailCost k D R M := by
  have hr := h.radius
  have hd := h.bound
  have hh := ac_nn k hd (show 0 ≤ R+2 by positivity) hM
  unfold tailCost modulus
  have hi := sub_pos.mpr shrink_lt
  positivity

theorem step_cost (k : ℕ) (D R M : ℝ) (n : ℕ) :
    modulus k D R M * shrink^n =
      tailCost k D R M * shrink^n - tailCost k D R M * shrink^(n+1) := by
  have h := (sub_pos.mpr shrink_lt).ne'
  rw [tailCost,pow_succ]
  field_simp

end Incidence

end PMix.Fixed
