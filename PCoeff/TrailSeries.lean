module

public import PCoeff.TrailChest
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Summing the polynomial chamber count with one dyadic gain -/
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

variable {f : Fin k → ℕ} {N₀ : ℕ}


abbrev Labels (k n : ℕ) := Fin k → Fin ((k+1)*(n+1))

def countCost (k : ℕ) (R : ℝ) (n : ℕ) :=
  (Fintype.card (Labels k n) : ℝ) * ((8*R)^k*(1/2:ℝ)^n)

theorem count_summable (k : ℕ) (R : ℝ) : Summable (countCost k R) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have ht := hh.comp_injective Nat.succ_injective
  refine (ht.mul_left (2*((k:ℝ)+1)^k*(8*R)^k)).congr ?_
  intro n
  simp only [Function.comp_apply,Nat.cast_succ,countCost,Labels,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,mul_pow,pow_succ]
  ring

end Strand

end Hinge

end Prism
end PMix.Fixed
