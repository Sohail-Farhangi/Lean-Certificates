module

public import PCoeff.AxisRate

/-! # Power, product and quotient rates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}


theorem Rate.pow (h : Rate a₁ a) (n : ℕ) : Rate (fun u ↦ a₁ u ^ n) (n*a) := by
  refine ⟨fun u hu ↦ pow_pos (h.1 u hu) _,?_⟩
  exact (h.2.const_mul (n:ℝ)).congr fun u ↦ by rw [log_pow,mul_div_assoc]

theorem Rate.mul (h : Rate a₁ a) (g : Rate t₁ t) :
    Rate (fun u ↦ a₁ u * t₁ u) (a+t) := by
  refine ⟨fun u hu ↦ mul_pos (h.1 u hu) (g.1 u hu),?_⟩
  refine (h.2.add g.2).congr' ?_
  filter_upwards [unit_small] with u hu
  rw [log_mul (h.1 u hu.1).ne' (g.1 u hu.1).ne',add_div]

theorem Rate.div (h : Rate a₁ a) (g : Rate t₁ t) :
    Rate (fun u ↦ a₁ u / t₁ u) (a-t) := by
  refine ⟨fun u hu ↦ div_pos (h.1 u hu) (g.1 u hu),?_⟩
  refine (h.2.sub g.2).congr' ?_
  filter_upwards [unit_small] with u hu
  rw [log_div (h.1 u hu.1).ne' (g.1 u hu.1).ne',sub_div]

theorem Rate.zero (h : Rate a₁ a) (ha : a < 0) :
    Tendsto a₁ (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_exp_atBot.comp (h.2.neg_mul_atTop ha size_top)).congr' ?_
  filter_upwards [unit_small] with u hu
  exact (congrArg Real.exp (div_mul_cancel₀ _ (steps_pos hu).ne')).trans (exp_log (h.1 u hu.1))

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
